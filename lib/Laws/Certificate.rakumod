#| Verification certificates (.rakucert) and their independent validation
#| (Milestone 8).  See docs/certificates.md and experiments/m8/NOTES.md.
#|
#| A certificate records, for one established theorem, every solver query
#| its proof consists of (exact SMT-LIB text), bound to digests of the
#| proposition, the definitions it relies on, the object models of the
#| classes involved and the foundation version.  Validation:
#|
#|   1. checks the certificate's format and its content digest;
#|   2. re-derives the theorem's obligations from the *current* sources and
#|      requires the identical set of queries (binding: any change to the
#|      law, the implementation or the foundation invalidates it);
#|   3. re-solves every query with each available solver, in fresh one-shot
#|      processes, independently of the verifier that produced it;
#|   4. validates the certificates of the theorems the queries assume,
#|      recursively;
#|   5. checks every proof object with the independent checker for its
#|      format (cvc5 CPC proofs with Ethos, Laws::ProofCheck) against the
#|      query derived now; a proof that does not check, or that cannot be
#|      checked because no checker for its format is available, rejects the
#|      certificate.
#|
#| The trust level is the weakest over all queries and dependencies:
#|   proof-checked  >  cross-checked (two different solvers answered unsat)
#|                  >  solver-trusted (one solver answered unsat)
#| The structure of the proof (induction, cases, rewriting, the generation
#| of the queries) remains in the trusted computing base (docs/tcb.md).
use JSON::Fast;
use Digest::SHA256::Native;
use SExpression;
use SMT::LIB;
use SMT::Backend;
use SMT::Solver;
use Laws::Semantics;
use Laws::Frontend;
use Laws::ProofCheck;
use Laws::Distribution;
unit module Laws::Certificate;

our constant FORMAT = 'laws-cert/1';
our constant LEVELS = <none solver-trusted cross-checked proof-checked>;

sub level-min(*@l) { @l ?? @l.min({ LEVELS.first($_, :k) // 0 }) !! 'none' }

#| Solvers available on this machine (identity strings), probed once.
our sub available-solvers(--> List) is export {
    state @found = do {
        my @s;
        for <z3 cvc5> -> $b {
            my $v = try SMT::Solver.new(:backend($b), :timeout(5));
            if $v { @s.push: $b => $v.identity; try $v.close }
        }
        @s
    };
    @found.List
}

#| Independent proof checkers available: format => identity.  Ethos checks
#| cvc5 CPC proofs; it needs the CPC signature of the same cvc5 version
#| (LAWS_ETHOS, LAWS_CPC; see Laws::ProofCheck).
our sub available-checkers(--> List) is export {
    with Laws::ProofCheck::checker() { return (.<format> => .<identity>,) }
    ()
}

sub strip-comments(Str $s --> Str) { $s.lines.grep({ !.trim.starts-with(';') }).join("\n") }
sub facts-of(Str $smt --> List) { $smt.lines.grep(*.starts-with('; fact ')).map(*.substr(7).trim).unique.List }

#| Re-solve one query in a fresh session of the given backend.
our sub resolve-query(Str $smt, Str $backend, Real :$timeout = 30 --> Str) is export {
    my $script = try parse-script(strip-comments($smt));
    return "error: the query does not parse ({$!.message.lines.head})" without $script;
    my $s = try SMT::Solver.new(:$backend, :$timeout);
    return "unavailable" without $s;
    LEAVE { try $s.close }
    my @r = try $s.eval($script);
    return "error: {$!.message.lines.head}" if $!;
    my @st = @r.grep(SMT::Backend::Status);
    return 'error: the query has no check-sat' unless @st;
    @st[*-1].Str.lc
}

#| Digests binding a theorem to its current sources.
sub bindings($session, Str $id --> Hash) {
    my $p = $session.project;
    my $ti = $p.theorems{$id} // return %();
    return %() unless $ti.theorem;
    my %defs = $p.definitions;
    my @deps = $session.verifier.definitions-of($id);
    my $prop = $ti.theorem.proposition.Str;
    my $text = ($prop, |@deps.map({ %defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! '' })).join("\n");
    %( proposition => $prop, proposition-digest => sha256-hex($prop),
       definitions => @deps.map({ $_ => sha256-hex(%defs{$_} ?? serialize-sexpr(%defs{$_}.sexpr) !! 'unsupported') }).Hash,
       classes => class-models($text).map({ .key => sha256-hex(.value) }).Hash,
       foundation => Laws::Semantics::VERSION )
}

#| The obligations of an established result: each PROVEN outcome, with its
#| query (or 'normalization' when no solver query was needed).
sub obligations($r --> List) {
    $r.outcomes.grep(*.status eq 'PROVEN').map({
        my $q = .smt;
        %( id => .goal.id, kind => .goal.kind, description => .goal.description,
           method => ($q ?? 'smt' !! 'normalization'),
           |($q ?? (query => $q, query-digest => sha256-hex($q), assumes => facts-of($q)) !! ()) )
    }).sort(*.<id>).List
}

sub content-digest(%c --> Str) {
    my %d = %c; %d<digest>:delete;
    sha256-hex(to-json(%d, :sorted-keys, :!pretty))
}

#| Certificates for the given (established) theorems and everything they
#| rely on.  The session must have been opened with :keep-smt and without a
#| cache (every query must have been posed in this run).
our sub certify($session, @ids --> Hash) is export {
    my %out;
    my @todo = @ids;
    my %seen;
    my @solvers = available-solvers();
    while @todo {
        my $id = @todo.shift;
        next if %seen{$id}++;
        if $id.starts-with('foundation::') {
            my $fo = $session.engine.foundation-outcomes{$id} // next;
            %out{$id} = finish(%( format => FORMAT, identity => $id, kind => 'foundation',
                foundation => Laws::Semantics::VERSION,
                # a case closed by normalization (e.g. elems(()) >= 0) has no query
                obligations => $fo.map({ %( id => .goal.id, kind => .goal.kind, description => 'foundation lemma: ' ~ .goal.id,
                    |(.smt ?? (method => 'smt', query => .smt, query-digest => sha256-hex(.smt), assumes => facts-of(.smt))
                           !! (method => 'normalization',)) ) }).List ), @solvers);
            next;
        }
        my $r = $session.verifier.results{$id};
        unless $r && $r.status eq 'PROVEN' {
            %out{$id} = %( error => "not established ({$r ?? $r.status !! 'not verified'}); only PROVEN theorems are certified" );
            next;
        }
        if $r.cached {
            %out{$id} = %( error => 'the result came from the cache; certify with --no-cache so that every query is posed' );
            next;
        }
        if $r.trust ne 'solver' {
            %out{$id} = %( error => 'the result rests on a Lean proof (proofs/*.lean); certificates hold SMT queries only, '
                ~ 'so `laws check` re-checks it with Lean' );
            next;
        }
        my @obl = obligations($r);
        my %c = format => FORMAT, identity => $id, kind => $r.kind, strategy => $r.strategy,
                |bindings($session, $id), obligations => @obl,
                verifier => %( name => 'laws', rakudo => $*RAKU.compiler.version.Str );
        %out{$id} = finish(%c, @solvers);
        @todo.append: @obl.map({ |(.<assumes> // ()) }).unique;
    }
    %out
}

sub finish(%c, @solvers --> Hash) {
    # record which solvers answered unsat (informative: validation re-solves)
    for %c<obligations>.list -> %o {
        next unless %o<method> eq 'smt';
        %o<results> = @solvers.map({ .key => resolve-query(%o<query>, .key) }).Hash;
        # a proof object for the independent checker, when one is installed
        # and cvc5 can produce a proof that checks completely
        with Laws::ProofCheck::checker() -> $chk {
            my %p = Laws::ProofCheck::prove(%o<query>);
            if %p<status> eq 'checked' {
                %o<proof> = %( format => $chk<format>, checker => $chk<identity>,
                               signature-digest => $chk<signature-digest>, text => %p<proof>, premises => %p<premises> );
            } else {
                %o<proof-attempt> = %( status => %p<status>, detail => %p<detail> );
            }
        }
    }
    %c<assumes> = %c<obligations>.map({ |(.<assumes> // ()) }).unique.sort.List;
    %c<digest> = content-digest(%c);
    %c
}

our sub certificate-file(IO::Path $root, Str $id --> IO::Path) is export {
    $root.add('certs').add($id.subst('::', '.', :g).subst(/<-[\w.\[\]-]>/, '_', :g) ~ '.rakucert')
}

#| Validate one certificate document against the current project.
#| Returns %( status => VALID|REJECTED, trust => level, reasons => [...] ).
#| Replay hints from certificates: obligation id => recorded query, from
#| the project's certs/ first, then those installed with distributions.
#| Certificates in an unknown format or whose content digest does not
#| match are skipped. A hint is not evidence (see Laws::ProofEngine).
our sub certificate-hints(IO::Path $root --> Hash) is export {
    my @texts = |($root.add('certs').d ?? $root.add('certs').dir(test => *.ends-with('.rakucert')).sort.map(*.slurp) !! ()),
                |Laws::Distribution::installed-certificates();
    my %h;
    for @texts -> $t {
        my %c = (try from-json($t)) // next;
        next unless %c && (%c<format> // '') eq FORMAT && (%c<digest> // '') eq content-digest(%c);
        for (%c<obligations> // ()).list -> %o {
            %h{%o<id>} //= %o<query> if %o<method> eq 'smt' && %o<query>;
        }
    }
    %h
}

#| Validate a certificate.  %memo (identity and digest => result) is
#| shared by the certificates of one run, so that each dependency is
#| validated once rather than once per certificate that assumes it.
our sub validate($session, %c, :%certs = {}, :%seen = {}, :%memo = {} --> Hash) is export {
    my $mkey = "{%c<identity> // ''} {%c<digest> // ''}";
    return %memo{$mkey} if %memo{$mkey}:exists && !%seen{%c<identity> // ''};
    my %v = validate-one($session, %c, :%certs, :%seen, :%memo);
    %memo{$mkey} = %v;
    %v
}

sub validate-one($session, %c, :%certs, :%seen, :%memo --> Hash) {
    my @why;
    my sub reject(Str $m) { %( status => 'REJECTED', trust => 'none', reasons => [|@why, $m] ) }
    return reject("unknown certificate format {%c<format> // '(none)'}") unless (%c<format> // '') eq FORMAT;
    return reject('the certificate was modified: its content digest does not match') unless (%c<digest> // '') eq content-digest(%c);
    my $id = %c<identity> // return reject('no identity');
    return reject("circular certificate dependency through $id") if %seen{$id};
    my %seen2 = |%seen, $id => True;
    my @levels;
    if (%c<kind> // '') eq 'foundation' {
        return reject("certificate for foundation {%c<foundation>}, current is {Laws::Semantics::VERSION}")
            unless (%c<foundation> // '') eq Laws::Semantics::VERSION;
        my $fo = $session.engine.foundation-outcomes{$id}
            // return reject("$id is not a foundation lemma of this verifier");
        my %now = $fo.map({ .goal.id => .smt }).Hash;
        for %c<obligations>.list -> %o {
            return reject("foundation query {%o<id>} differs from the verifier's")
                unless (%now{%o<id>} // '') eq (%o<method> eq 'normalization' ?? '' !! %o<query>);
        }
        return reject('missing foundation obligations') unless %now.keys.sort eqv %c<obligations>.map(*.<id>).sort;
    } else {
        my $ti = $session.project.theorems{$id} // return reject("$id is not a theorem of this project");
        # 2. binding to the current proposition, definitions, classes, foundation
        my %b = bindings($session, $id);
        for <proposition-digest foundation> -> $k {
            return reject("not bound to the current {$k.subst('-digest', '')}: the law or the foundation changed")
                unless (%c{$k} // '') eq (%b{$k} // '');
        }
        return reject('not bound to the current implementation: a definition it relies on changed')
            unless (%c<definitions> // {}) eqv %b<definitions>;
        return reject('not bound to the current classes: an object model changed') unless (%c<classes> // {}) eqv %b<classes>;
        # the same obligations, with the same queries, are derived now
        my $r = $session.verifier.results{$id} // $session.verifier.verify($id);
        return reject("$id is not established by the current verifier ({$r.status})") unless $r.status eq 'PROVEN';
        return reject('the current result came from the cache: validate with --no-cache') if $r.cached;
        my %now = obligations($r).map({ .<id> => $_ }).Hash;
        my %then = %c<obligations>.map({ .<id> => $_ }).Hash;
        return reject("the obligations differ from those derived now (missing: {(%now.keys (-) %then.keys).keys.sort.join(', ') || '-'}; "
            ~ "extra: {(%then.keys (-) %now.keys).keys.sort.join(', ') || '-'})") unless %now.keys.sort eqv %then.keys.sort;
        for %then.kv -> $oid, %o {
            return reject("obligation $oid: method differs") unless %o<method> eq %now{$oid}<method>;
            return reject("obligation $oid: the query differs from the one derived from the current sources")
                if %o<method> eq 'smt' && %o<query> ne %now{$oid}<query>;
        }
    }
    # 3. every query re-solved, independently, by each available solver
    my @solvers = available-solvers();
    return reject('no solver available to validate the queries') unless @solvers;
    for %c<obligations>.list -> %o {
        # closed by the normalizer without a query: part of the TCB (docs/tcb.md), not a solver answer
        if %o<method> eq 'normalization' { @why.push: "obligation {%o<id>}: closed by normalization (trusted verifier code, no query)"; next }
        return reject("obligation {%o<id>}: query digest mismatch") unless sha256-hex(%o<query>) eq %o<query-digest>;
        my @unsat;
        for @solvers -> $s {
            my $a = resolve-query(%o<query>, $s.key);
            if $a eq 'unsat' { @unsat.push: $s.key }
            elsif $a eq 'sat' { return reject("obligation {%o<id>}: {$s.value} finds the query satisfiable: the obligation does not hold") }
            else { @why.push: "obligation {%o<id>}: {$s.value} answered $a" }
        }
        return reject("obligation {%o<id>}: no solver confirmed it") unless @unsat;
        # 5. proof objects: only with an independent checker for their format
        # a proof object that cannot be checked is never accepted: it would
        # be read as evidence that it is not
        my $checked = False;
        with %o<proof> {
            my $fmt = .<format> // '(none)';
            return reject("obligation {%o<id>}: proof in format $fmt cannot be checked: no independent checker for it is available")
                unless available-checkers().first(*.key eq $fmt);
            my $chk = Laws::ProofCheck::checker();
            @why.push: "obligation {%o<id>}: the proof was produced against a different CPC signature; checked with the installed one"
                if (.<signature-digest> // '') ne $chk<signature-digest>;
            my %r = Laws::ProofCheck::check-proof(%o<query>, .<text> // '');
            return reject("obligation {%o<id>}: the proof object does not check ({%r<status>}: {%r<detail>})")
                unless %r<status> eq 'checked';
            $checked = True;
        }
        @levels.push: $checked ?? 'proof-checked' !! @unsat >= 2 ?? 'cross-checked' !! 'solver-trusted';
    }
    # 4. the theorems the queries assume
    for (%c<assumes> // ()).list -> $dep {
        my %d = %certs{$dep} // do {
            my $f = certificate-file($session.root, $dep);
            $f.e ?? (try from-json($f.slurp)) // %() !! %()
        };
        return reject("depends on $dep, which has no certificate") unless %d;
        my %v = validate($session, %d, :%certs, :seen(%seen2), :%memo);
        return reject("depends on $dep, whose certificate is rejected: {%v<reasons>[*-1]}") unless %v<status> eq 'VALID';
        @levels.push: %v<trust>;
    }
    %( status => 'VALID', trust => level-min(|@levels) , reasons => @why )
}
