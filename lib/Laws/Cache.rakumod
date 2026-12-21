#| Dependency-aware, authenticated verification cache.
#|
#| An entry records a PROVEN or REFUTED result together with
#|   * its own key material: verifier version, semantic foundation version,
#|     solver identity, limits, policy, the normalized proposition, the IR
#|     of every implementation definition it relies on, and its proof
#|     guidance;
#|   * the identities and key digests of the theorems it used.
#| A lookup succeeds only if the entry's HMAC verifies with the cache
#| secret, its own key material is unchanged, and every theorem it used is
#| itself currently established with an unchanged digest (checked
#| recursively, so invalidation is transitive).  Unauthenticated, malformed
#| or stale entries are ignored and re-verified, never trusted.
use JSON::Fast;
use Digest::HMAC;
use Digest::SHA256::Native;
use SExpression;
use Laws::IR;
use Laws::Semantics;
use Laws::Report;
use Laws::Verifier;
use Laws::Frontend;
unit module Laws::Cache;

our constant FORMAT = 'laws-cache/1';

class Cache is export {
    has IO::Path $.dir is required;
    has Str $.secret is required;
    has $.verifier is rw;
    has %!digest;          # identity => own-key digest computed this run
    has Int $.hits = 0;
    has Int $.misses = 0;
    has Int $.rejected = 0;

    #| Default cache: <root>/.laws/cache, secret from LAWS_CACHE_SECRET or
    #| a per-user key file outside the project tree.
    method for-project(IO() $root --> Cache) {
        my $secret = %*ENV<LAWS_CACHE_SECRET> // do {
            my $home = %*ENV<HOME>.IO.add('.config/laws');
            $home.mkdir unless $home.e;
            my $f = $home.add('cache-secret');
            unless $f.e {
                $f.spurt((^256).roll(32).map(*.fmt('%02x')).join);
                try $f.chmod(0o600);
            }
            $f.slurp.trim
        };
        self.new(:dir($root.add('.laws').add('cache')), :$secret)
    }

    method !file(Str $id --> IO::Path) { $!dir.add(sha256-hex($id) ~ '.json') }

    method key-material($ti, @deps, $verifier, $engine --> Str) {
        my $p = $verifier.project;
        my %defs = $p.definitions;
        my $proof = $verifier.proof-for($ti);
        my $text = ($ti.theorem.proposition.Str, |@deps.map({ %defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! '' })).join("\n");
        my %m = classes => class-models($text), format => FORMAT, verifier => Laws::Report::VERSION, foundation => Laws::Semantics::VERSION,
            solver => (try $engine.solver-identity) // 'unknown', limits => $engine.limits.Hash,
            policy => 'strict', rakudo => $*RAKU.compiler.version.Str,
            theorem => $ti.theorem.proposition.Str, kind => $ti.kind,
            definitions => @deps.map({ $_ => (%defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! 'unsupported') }).Map,
            proof => $proof ?? $proof.source-text !! '',
            step-exprs => $p.proof-units{$ti.unit} ?? $p.proof-units{$ti.unit}.step-exprs.keys.sort.join(',') !! '';
        my $k = to-json(%m, :sorted-keys, :!pretty);
        %!digest{$ti.identity} = sha256-hex($k);
        $k
    }

    #| A theorem's digest: for a project theorem, its own key (computed
    #| this run); for a foundation lemma, the foundation version with its
    #| identity.  A foundation lemma is fixed by the version, and a
    #| generated one (fold-bound:…, accumulator:…) names a hash of its
    #| content; it was proved under the same solver and limits, which are
    #| part of every key.
    method digest(Str $id) {
        $id.starts-with('foundation::') ?? sha256-hex("foundation {Laws::Semantics::VERSION} $id") !! %!digest{$id}
    }

    method lookup(Str $id, Str $key) {
        my $f = self!file($id);
        unless $f.e { $!misses++; return Nil }
        my %e = try from-json($f.slurp);
        unless %e && %e<payload> && %e<mac> && hmac-hex($!secret, %e<payload>, &sha256) eq %e<mac> {
            $!rejected++;
            return Nil;
        }
        my %p = from-json(%e<payload>);
        unless %p<identity> eq $id && %p<key-digest> eq sha256-hex($key) {
            $!misses++; return Nil;
        }
        # every theorem it relied on must still be established, unchanged
        for %p<dependencies>.kv -> $dep, $digest {
            if $dep.starts-with('foundation::') {
                unless self.digest($dep) eq $digest { $!misses++; return Nil }
                next;
            }
            my $r = $!verifier.verify($dep);
            unless $r.established && (self.digest($dep) // '') eq $digest {
                $!misses++; return Nil;
            }
        }
        $!hits++;
        my $ti = $!verifier.project.theorems{$id};
        TheoremResult.new(:identity($id), :kind(%p<kind>), :status(%p<status>), :strategy(%p<strategy>),
            :loc($ti.decl.loc), :cached, :exported($ti.decl.exported),
            :definitions(%p<definitions>.list), :theorems(%p<dependencies>.keys.sort),
            :counterexample(%p<counterexample> // {}), :cached-obligations(%p<obligations>.list))
    }

    method store(Str $id, Str $key, $r) {
        return unless $r.status eq 'PROVEN' | 'REFUTED';
        my %deps = $r.theorems.map({ $_ => (self.digest($_) // return) });
        my %p = identity => $id, key-digest => sha256-hex($key), status => $r.status, strategy => $r.strategy,
            kind => $r.kind, definitions => $r.definitions.List, dependencies => %deps,
            obligations => $r.outcomes.map(*.Hash).Array,
            |(counterexample => $r.counterexample if $r.counterexample);
        # model values that are not JSON (objects, type objects): their .raku
        my sub plain($x) {
            given $x {
                when Associative { $x.map({ .key => plain(.value) }).Hash }
                when Positional | Seq { $x.map(&plain).Array }
                when Int | Bool | Str | Num | Rat | FatRat | Any:U { $x }
                default { $x.raku }
            }
        }
        my $payload = to-json(plain(%p), :sorted-keys, :!pretty);
        $!dir.mkdir unless $!dir.e;
        my $tmp = self!file($id).sibling(self!file($id).basename ~ ".tmp$*PID");
        $tmp.spurt(to-json(%( format => FORMAT, :$payload, mac => hmac-hex($!secret, $payload, &sha256) ), :sorted-keys));
        $tmp.rename(self!file($id));
    }

    method clear(--> Int) {
        return 0 unless $!dir.e;
        my $n = 0;
        for $!dir.dir.grep(*.extension eq 'json') { .unlink; $n++ }
        $n
    }
}
