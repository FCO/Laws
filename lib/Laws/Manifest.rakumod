#| Protected laws: an authenticated verification manifest (laws.lock).
#|
#| `laws protect` records, for every law and lemma, a digest of its exact
#| statement (signature and body text, and its logical form), and
#| authenticates the file with an HMAC under a key held outside the project
#| (LAWS_PROTECT_KEY, or ~/.config/laws/protect-key).  `laws check` then
#| fails with ERROR if a protected law was removed, renamed or changed in
#| any way, or if the manifest itself was edited.
#|
#| What this does and does not protect against is documented in
#| SECURITY.md: an agent that can read the key can re-protect weakened laws;
#| the key must be withheld from untrusted agents (or the manifest compared
#| against a reviewed copy in CI) for the protection to be meaningful.
use JSON::Fast;
use Digest::HMAC;
use Digest::SHA256::Native;
use Laws::Diagnostic;
use Laws::IR;
use Laws::Frontend;
unit module Laws::Manifest;

our constant FORMAT = 'laws-lock/1';

our sub protect-key(--> Str) is export {
    return %*ENV<LAWS_PROTECT_KEY> if %*ENV<LAWS_PROTECT_KEY>;
    my $f = %*ENV<HOME>.IO.add('.config/laws/protect-key');
    $f.e ?? $f.slurp.trim !! Str
}

our sub ensure-protect-key(--> Str) is export {
    return $_ with protect-key();
    my $dir = %*ENV<HOME>.IO.add('.config/laws');
    $dir.mkdir unless $dir.e;
    my $f = $dir.add('protect-key');
    $f.spurt((^256).roll(32).map(*.fmt('%02x')).join);
    try $f.chmod(0o600);
    $f.slurp.trim
}

sub statement-digest(TheoremInfo $ti --> Str) {
    my $text = "{$ti.kind} {$ti.decl.name}({$ti.decl.signature.trim.subst(/\s+/, ' ', :g)}) "
             ~ "\{ {$ti.decl.body.trim.subst(/\s+/, ' ', :g)} \}";
    my $logic = $ti.theorem ?? $ti.theorem.proposition.Str !! 'unsupported';
    sha256-hex("$text\n$logic\n{$ti.decl.exported}")
}

our sub write-manifest(Project $p, IO::Path $file, Str $key --> Int) is export {
    my %th = $p.theorems;
    my %laws = %th.keys.sort.map({ $_ => %( kind => %th{$_}.kind, statement => statement-digest(%th{$_}),
                                            file => %th{$_}.decl.loc.file ) });
    my $payload = to-json(%( format => FORMAT, laws => %laws ), :sorted-keys);
    $file.spurt(to-json(%( format => FORMAT, :$payload, mac => hmac-hex($key, $payload, &sha256) ), :sorted-keys) ~ "\n");
    %laws.elems
}

#| Diagnostics for every violation of the manifest (empty if none or no manifest).
our sub check-manifest(Project $p, IO::Path $file --> List) is export {
    return () unless $file.e;
    my @d;
    my $loc = Laws::IR::Loc.new(:file($file.basename));
    my %doc = try from-json($file.slurp);
    unless %doc && %doc<payload> && %doc<mac> {
        return (Diagnostic.new(:code<manifest>, :message("{$file.basename} is malformed"), :$loc),);
    }
    my $key = protect-key();
    without $key {
        return (Diagnostic.new(:code<manifest>, :$loc,
            :message("{$file.basename} exists but no protection key is available to authenticate it "
                     ~ "(set LAWS_PROTECT_KEY); protected laws cannot be checked")),);
    }
    unless hmac-hex($key, %doc<payload>, &sha256) eq %doc<mac> {
        return (Diagnostic.new(:code<manifest>, :$loc,
            :message("{$file.basename} failed authentication: it was modified, or protected with a different key")),);
    }
    my %m = from-json(%doc<payload>);
    my %th = $p.theorems;
    for %m<laws>.kv -> $id, %e {
        my $ti = %th{$id};
        unless $ti {
            @d.push: Diagnostic.new(:code<protected-law>, :$loc,
                :message("protected {%e<kind>} $id was removed or renamed (it was declared in {%e<file>})"));
            next;
        }
        unless statement-digest($ti) eq %e<statement> {
            @d.push: Diagnostic.new(:code<protected-law>, :loc($ti.decl.loc),
                :message("protected {%e<kind>} $id was changed; protected laws may not be modified without re-protecting them"));
        }
    }
    @d.List
}
