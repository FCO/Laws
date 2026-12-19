#| Published verification evidence of law libraries (Milestone 6).
#|
#| A distribution that publishes laws may ship EVIDENCE.json: for each
#| exported theorem it established, a digest of exactly what was proven
#| (foundation version, proposition, the IR of every definition relied on,
#| the theorems used).  Evidence is NEVER accepted as proof: an importing
#| project re-verifies every imported theorem it uses.  Evidence is a
#| cross-check: an entry whose digest does not match the installed sources
#| is stale and is rejected with a diagnostic, and a published PROVEN claim
#| that does not hold locally is reported.  (Checkable certificates, which
#| can replace re-verification, are Milestone 8.)
use JSON::Fast;
use Digest::SHA256::Native;
use SExpression;
use Laws::Semantics;
use Laws::Diagnostic;
use Laws::Frontend;
unit module Laws::Evidence;

our constant FORMAT = 'laws-evidence/1';

#| Digest of what a theorem states and relies on (independent of solver,
#| limits and machine).
our sub evidence-digest($verifier, Str $id --> Str) is export {
    my $p = $verifier.project;
    my $ti = $p.theorems{$id} // return Str;
    return Str unless $ti.theorem;
    my %defs = $p.definitions;
    my @deps = $verifier.definitions-of($id);
    my $text = ($ti.theorem.proposition.Str, |@deps.map({ %defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! '' })).join("\n");
    my %m = classes => class-models($text), format => FORMAT, foundation => Laws::Semantics::VERSION, theorem => $ti.theorem.proposition.Str,
            definitions => @deps.map({ $_ => (%defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! 'unsupported') }).Map;
    sha256-hex(to-json(%m, :sorted-keys, :!pretty))
}

#| Evidence document for the project's exported, established theorems.
our sub evidence-document($session --> Hash) is export {
    my $v = $session.verifier;
    my @entries;
    for $session.check.grep({ .exported && .status eq 'PROVEN' }).sort(*.identity) -> $r {
        @entries.push: %( identity => $r.identity, status => $r.status, digest => evidence-digest($v, $r.identity),
                          theorems => $r.theorems.List, definitions => $r.definitions.List );
    }
    my $solver = (try $session.engine.solver-identity) // 'unknown';
    %( format => FORMAT, foundation => Laws::Semantics::VERSION, solver => $solver,
       trust => 'solver-trusted: re-verify before use (evidence is not a proof)', theorems => @entries )
}

#| Diagnostics for the evidence of imported library units.
our sub check-evidence($session --> List) is export {
    my $p = $session.project;
    my $v = $session.verifier;
    my @d;
    my %seen;
    for $p.law-units.values.grep({ .origin eq 'library' && .evidence }) -> $u {
        my $ev = $u.evidence;
        next if %seen{$u.dist}++ && False;
        unless $ev ~~ Associative && ($ev<format> // '') eq FORMAT {
            @d.push: Diagnostic.new(:severity<warning>, :code<evidence-format>,
                :message("evidence of {$u.dist || $u.name} has an unknown format and was ignored"));
            next;
        }
        for $ev<theorems>.list.grep({ .<identity>.starts-with($u.name ~ '::') }) -> %e {
            my $id = %e<identity>;
            my $local = evidence-digest($v, $id);
            if !$local.defined {
                @d.push: Diagnostic.new(:severity<warning>, :code<stale-evidence>,
                    :message("stale evidence rejected: {$u.dist} publishes $id, which the installed law files do not define"));
            } elsif $local ne (%e<digest> // '') || (%e<foundation> // $ev<foundation>) ne Laws::Semantics::VERSION {
                @d.push: Diagnostic.new(:severity<warning>, :code<stale-evidence>,
                    :message("stale evidence rejected: {$u.dist} evidence for $id does not match the installed sources "
                             ~ "(or foundation {Laws::Semantics::VERSION}); the theorem is verified locally instead"));
            } else {
                my $r = $v.results{$id};
                if $r && $r.status ne 'PROVEN' {
                    @d.push: Diagnostic.new(:severity<warning>, :code<evidence-mismatch>,
                        :message("{$u.dist} claims $id is PROVEN, but it is {$r.status} here; it is not used as a fact"));
                }
            }
        }
    }
    @d.List
}
