#| Verification condition generation and theorem-level verification.
#|
#| For a law  forall x. P(x) => C(x)  the verifier establishes:
#|   premises     P is satisfiable (otherwise the law is VACUOUS)
#|   safety       evaluating C never fails (division by zero, violated
#|                parameter or return constraints of called routines)
#|   admissible   every recursive definition used terminates on its domain
#|                (well-founded measure) and is failure-free; only then is
#|                its defining equation used as an axiom
#|   main         P => C, possibly split by proof guidance or induction
#| A law is PROVEN only if every obligation is PROVEN.
use Laws::IR;
use Digest::SHA256::Native;
use Laws::Diagnostic;
use Laws::Semantics;
use Laws::Eval;
use Laws::ProofEngine;
use Laws::Frontend;
use Laws::Frontend::Source;
use Laws::Lean;
use Laws::LeanProofs;
unit module Laws::Verifier;

constant B = Laws::IR::BoolT;
constant I = Laws::IR::IntT;

class TheoremResult is export {
    has Str $.identity is required;
    has Str $.kind = 'law';
    has Str $.status is required;     #= PROVEN REFUTED UNKNOWN UNSUPPORTED TIMEOUT VACUOUS ERROR CANCELLED
    has Str $.strategy = '';
    has Laws::IR::Loc $.loc = Laws::IR::NOWHERE;
    has Outcome @.outcomes;
    has %.counterexample;
    has Diagnostic @.diagnostics;
    has Str @.definitions;            #= implementation identities relied on
    has Str @.theorems;               #= theorem identities relied on
    has Duration $.time;
    has Bool $.exported = False;
    has Str $.trust = 'solver';
    has Bool $.cached = False;
    has @.cached-obligations;         #= obligation summaries of a cached result
    method established(--> Bool) { $!status eq 'PROVEN' }
    #| JSON-safe data: exact rationals become "n/d" strings (a JSON number
    #| would be a lossy binary float), objects their .raku.
    sub jsonable($x) {
        given $x {
            when FatRat | Rat { $x.denominator == 1 ?? $x.numerator !! "{$x.numerator}/{$x.denominator}" }
            when Associative { $x.map({ .key => jsonable(.value) }).Hash }
            when Positional | Seq { $x.map(&jsonable).Array }
            when Num { $x.isNaN || $x == Inf | -Inf ?? $x.raku !! $x }   # JSON has no NaN/Inf
            when Int | Bool | Str { $x }
            default { $x.defined ?? $x.raku !! $x }
        }
    }
    method Hash() {
        %( identity => $!identity, kind => $!kind, status => $!status, strategy => $!strategy,
           location => $!loc.Hash, trust => ($!status eq 'PROVEN' ?? $!trust !! 'none'), cached => $!cached,
           exported => $!exported,
           obligations => jsonable($!cached ?? @!cached-obligations !! @!outcomes.map(*.Hash)),
           unresolved => jsonable($!cached ?? @!cached-obligations.grep({ .<status> ne 'PROVEN' | 'SATISFIABLE' })
                                   !! @!outcomes.grep(*.status ne 'PROVEN' | 'SATISFIABLE').map(*.Hash)),
           |(:counterexample(jsonable(%!counterexample)) if %!counterexample),
           diagnostics => @!diagnostics.map(*.Hash).Array,
           dependencies => %( definitions => @!definitions.List, theorems => @!theorems.List ),
           time => ($!time // 0).Num.round(0.001) )
    }
    method with(*%changes) { self.clone(|%changes) }
}

class CircularError is Exception {
    has Str $.detail is required;
    method message() { $!detail }
}

# -------------------------------------------------------------- safety ----

#| Collect failure-freedom obligations for evaluating a proposition.
#| Emits [path-props, goal-prop, description, loc, extra-vars].
our sub safety-obligations($p where Laws::IR::Prop | Laws::IR::Expr, %defs --> Array) is export {
    my @out;
    my sub emit(@path, $goal, $desc, $loc, @vars) { @out.push: [@path.List, $goal, $desc, $loc, @vars.List] }
    my sub se(Laws::IR::Expr $e, @path, @vars) {
        given $e {
            when Laws::IR::Const | Laws::IR::Var { }
            when Laws::IR::Prim {
                if $e.op eq 'bool.and' {
                    se($e.args[0], @path, @vars); se($e.args[1], [|@path, p-holds($e.args[0])], @vars);
                } elsif $e.op eq 'bool.or' {
                    se($e.args[0], @path, @vars); se($e.args[1], [|@path, p-not(p-holds($e.args[0]))], @vars);
                } else {
                    se($_, @path, @vars) for $e.args;
                }
                with precondition($e) {
                    emit(@path, $_, "{$e.op} at {$e.loc}: {precondition-text($e.op)}", $e.loc, @vars);
                }
            }
            when Laws::IR::If {
                se($e.cond, @path, @vars);
                se($e.then, [|@path, p-holds($e.cond)], @vars);
                se($e.else, [|@path, p-not(p-holds($e.cond))], @vars);
            }
            when Laws::IR::Lambda {
                # the block is applied to elements of the list: its body must
                # be failure-free for every value of its parameters (a
                # sufficient condition, independent of the list's contents)
                se($e.body, @path, [|@vars, |$e.params]);
            }
            when Laws::IR::Let {
                se($e.value, @path, @vars);
                se(substitute($e.body, %($e.var.name => $e.value)), @path, @vars);
            }
            when Laws::IR::Call {
                se($_, @path, @vars) for $e.args;
                my $d = %defs{$e.fn} // return;
                my %s = $d.params.map(*.name) Z=> $e.args;
                my @pre;
                for $d.params -> $prm {
                    for $prm.premises -> $pp0 {
                        # AsciiStr membership holds for every Str the IR denotes (the
                        # foundation's Str operations are closed over AsciiStr), so it
                        # is no obligation; of a hash's membership only sortedness
                        # remains (kept by every hash operation: proved lemmas)
                        my $pp = $pp0;
                        if $pp ~~ Laws::IR::Holds && $pp.expr ~~ Laws::IR::Prim {
                            next if $pp.expr.op eq 'str.wf';
                            if $pp.expr.op.starts-with('hash.wf:') {
                                $pp = p-holds(ir-prim($pp.expr.op.subst('hash.wf:', 'hash.sorted:'), Laws::IR::BoolT, |$pp.expr.args));
                            }
                        }
                        my $inst = substitute($pp, %s);
                        emit(@path, $inst, "argument of {$e.fn} at {$e.loc} must satisfy {$prm.raku-type} \${$prm.name}"
                            ~ " (otherwise the call dies with a type check failure)", $e.loc, @vars);
                        @pre.push: $inst;
                    }
                }
                unless $d.recursive {
                    my $body = substitute($d.body, %s);
                    se($body, [|@path, |@pre], @vars);
                    for $d.result-premises -> $rp {
                        emit([|@path, |@pre], substitute($rp, %(result => $body)),
                            "return value of {$e.fn} at {$e.loc} must satisfy its return constraint", $e.loc, @vars);
                    }
                }
            }
            default { }
        }
    }
    my sub sp(Laws::IR::Prop $q, @path, @vars) {
        given $q {
            when Laws::IR::Holds { se($q.expr, @path, @vars) }
            when Laws::IR::And {
                my @p = @path;
                for $q.props -> $c { sp($c, @p, @vars); @p.push($c) }
            }
            when Laws::IR::Or {
                my @p = @path;
                for $q.props -> $c { sp($c, @p, @vars); @p.push(p-not($c)) }
            }
            when Laws::IR::Not { sp($q.prop, @path, @vars) }
            when Laws::IR::Implies { sp($q.left, @path, @vars); sp($q.right, [|@path, $q.left], @vars) }
            when Laws::IR::Quantified { sp($q.body, @path, [|@vars, |$q.vars]) }
            default { }
        }
    }
    $p ~~ Laws::IR::Expr ?? se($p, [], []) !! sp($p, [], []);
    @out
}

# ------------------------------------------------------------ verifier ----

class Verifier is export {
    has Project $.project is required;
    has Engine $.engine is required;
    has %.results;                    #= identity => TheoremResult
    has %!acc-lemmas;                 #= fold key => Fact or Nil (accumulator generalization)
    has %.admissible;                 #= definition identity => [status, outcomes, detail]
    has %!in-progress;
    has $!lean-checked;               #= LeanProofs of proofs/*.lean, checked on first need
    has Bool $.use-lean = True;       #= use proofs/*.lean (laws check --no-lean: solver trust only)
    has &.reproduce;                  #= optional: (TheoremInfo, %values --> Str) runs the real implementation
    has &.cache-lookup;               #= optional: (identity, key-material --> TheoremResult|Nil)
    has &.cache-store;
    has &.key-material;               #= optional: (TheoremInfo, @deps --> Str)

    method defs() { $!project.definitions }

    #| Proof guidance for a theorem, if any.
    method proof-for(TheoremInfo $ti) {
        my $pu = $!project.proof-units{$ti.unit} // return Nil;
        $pu.proofs{$ti.decl.name}
    }

    #| Resolve a theorem name as seen from unit $unit.
    method resolve-theorem(Str $name, TheoremInfo $from --> TheoremInfo) {
        my %all = $!project.theorems;
        return %all{$name} if $name.contains('::') && %all{$name};
        with %all{"{$from.unit}::$name"} { return $_ }
        for $from.imports -> $m {
            with %all{"{$m}::$name"} { return $_ if .decl.exported }
        }
        Nil
    }

    #| Theorems available to $ti for automatic selection, chosen
    #| deterministically (independent of verification order):
    #|   * exported theorems of units it imports (verified first; import
    #|     cycles make the facts unavailable, never assumed);
    #|   * theorems of its own unit that precede it: lemmas before laws,
    #|     then by file and position.
    #| Only established (PROVEN) theorems become facts.
    method visible-facts(TheoremInfo $ti --> List) {
        my @f;
        my %th = $!project.theorems;
        my $mine = order-key($ti);
        for %th.keys.sort -> $id {
            next if $id eq $ti.identity;
            my $other = %th{$id};
            my $usable = ($other.unit eq $ti.unit && order-key($other) before $mine)
                      || ($other.unit ne $ti.unit && $other.decl.exported && $other.unit ∈ $ti.imports);
            next unless $usable;
            my $r = try self.verify($id);
            next unless $r && $r.established;
            @f.push: self.fact($other);
        }
        @f.List
    }

    method fact(TheoremInfo $ti --> Fact) {
        my $prop = $ti.theorem.proposition;
        Fact.new(:identity($ti.identity), :$prop, :symbols(symbols-of($prop)))
    }

    #| Verify every discovered theorem (dependencies first when guidance
    #| names them).  Returns results in deterministic order.
    method verify-all(:@only = () --> List) {
        my %th = $!project.theorems;
        my @ids = %th.keys.sort;
        # lemmas first, then laws: lemmas are supporting knowledge
        @ids = |@ids.grep({ %th{$_}.kind eq 'lemma' }), |@ids.grep({ %th{$_}.kind ne 'lemma' });
        # with a selection, only it (and what it depends on) is verified
        for @ids -> $id { self.verify($id) if !@only || $id ∈ @only.Set || %th{$id}.decl.name ∈ @only.Set }
        my @sel = @only ?? @ids.grep({ $_ ∈ @only.Set || %th{$_}.decl.name ∈ @only.Set }) !! @ids;
        @sel.map({ %!results{$_} }).List
    }

    method verify(Str $id --> TheoremResult) {
        return %!results{$id} if %!results{$id}:exists;
        die CircularError.new(:detail("circular theorem dependency through $id")) if %!in-progress{$id};
        %!in-progress{$id} = True;
        LEAVE %!in-progress{$id}:delete;
        my $t0 = now;
        my $ti = $!project.theorems{$id};
        my $r = self!verify($ti);
        $r = $r.with(:time(now - $t0)) unless $r.cached;
        %!results{$id} = $r;
        $r
    }

    method !fail(TheoremInfo $ti, Str $status, Str $why, :$loc, *%o --> TheoremResult) {
        TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :$status, :loc($ti.decl.loc), :exported($ti.decl.exported),
            :diagnostics(Diagnostic.new(:code($status.lc), :message($why), :loc($loc // $ti.decl.loc))), |%o)
    }

    #| Definitions a theorem relies on (transitively).
    method definitions-of(Str $id --> List) {
        my $ti = $!project.theorems{$id} // return ();
        return () unless $ti.theorem;
        self!closure(dependencies($ti.theorem.proposition))
    }

    #| Transitive closure of definitions used.
    method !closure(Set $ids --> List) {
        my %seen; my @q = $ids.keys;
        my %defs = self.defs;
        while @q {
            my $d = @q.shift;
            next if %seen{$d}++;
            with %defs{$d} { @q.append: .callees }
        }
        %seen.keys.sort.List
    }

    method !verify(TheoremInfo $ti --> TheoremResult) {
        with $ti.problem {
            my $status = .code eq 'unsupported' ?? 'UNSUPPORTED' !! 'ERROR';
            return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :$status, :loc($ti.decl.loc),
                :exported($ti.decl.exported), :diagnostics($_));
        }
        my $th = $ti.theorem;
        my %defs = self.defs;
        my %unsup = $!project.unsupported-definitions;
        # unit-level problems (e.g. a module that could not be analysed)
        my $lu = $!project.law-units{$ti.unit} // $!project.proof-units{$ti.unit};
        # definitions relied on
        my @deps = self!closure(dependencies($th.proposition));
        for @deps -> $d {
            with %unsup{$d} {
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status<UNSUPPORTED>, :loc($ti.decl.loc),
                    :exported($ti.decl.exported), :definitions(@deps),
                    :diagnostics(Diagnostic.new(:code<unsupported>, :message("depends on {$d}: {.message}"),
                        :loc(.loc), :capability(.capability), :construct(.construct))));
            }
            unless %defs{$d}:exists {
                return self!fail($ti, 'ERROR', "unknown definition $d", :definitions(@deps));
            }
        }
        try {
            CATCH { when Laws::IR::IRError { return self!fail($ti, 'ERROR', "type error: {.detail}", :loc(.loc)) } }
            type-check($th.proposition, prim-signatures(), %defs);
        }
        # cache
        my $key;
        if &!key-material {
            $key = &!key-material($ti, @deps, self);
            with &!cache-lookup && &!cache-lookup($ti.identity, $key) { return $_ }
        }
        my @outcomes;
        my @diag;
        my @used-theorems;
        # admissibility of recursive definitions
        for @deps -> $d {
            next unless %defs{$d}.recursive;
            my $a = self.admissibility($d);
            @outcomes.append: $a<outcomes>.list;
            if $a<status> ne 'PROVEN' {
                @diag.push: Diagnostic.new(:code<admissibility>, :loc(%defs{$d}.loc),
                    :message("recursive definition $d is not established as total and failure-free: {$a<detail>}"),
                    :capability($a<capability> // ''));
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind),
                    :status($a<status> eq 'UNSUPPORTED' ?? 'UNSUPPORTED' !! $a<status> eq 'TIMEOUT' ?? 'TIMEOUT' !! 'UNKNOWN'),
                    :loc($ti.decl.loc), :@outcomes, :diagnostics(@diag), :definitions(@deps), :exported($ti.decl.exported));
            }
        }
        my @vars = $th.vars;
        my $n = 0;
        my sub gid($k) { "{$ti.identity}#{$k}-{++$n}" }

        # 1. premise satisfiability
        if $th.premises {
            my $o = $!engine.discharge(Goal.new(:id(gid('premises')), :kind<premises-satisfiable>,
                :description('the premises admit at least one value'), :@vars, :hyps($th.premises), :goal(Laws::IR::PTrue.new),
                :satisfiability, :loc($ti.decl.loc), :!auto-facts));
            @outcomes.push: $o;
            if $o.status eq 'UNSATISFIABLE' {
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status<VACUOUS>, :loc($ti.decl.loc), :@outcomes,
                    :definitions(@deps), :exported($ti.decl.exported),
                    :diagnostics(Diagnostic.new(:code<vacuous>, :loc($ti.decl.loc),
                        :message("the premises are contradictory: no value satisfies them, so the law states nothing"))));
            }
            if $o.status ne 'SATISFIABLE' {
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status($o.status eq 'TIMEOUT' ?? 'TIMEOUT' !! 'UNKNOWN'),
                    :loc($ti.decl.loc), :@outcomes, :definitions(@deps), :exported($ti.decl.exported),
                    :diagnostics(Diagnostic.new(:code<premises>, :message("satisfiability of the premises could not be established ({$o.status})"))));
            }
        }

        # 2. safety of evaluating the law
        my @safety-goals;
        for safety-obligations($th.conclusion, %defs) -> [$path, $goal, $desc, $loc, $qv] {
            @safety-goals.push: Goal.new(:id(gid('safety')), :kind<safety>, :description($desc),
                :vars(|@vars, |$qv), :hyps(|$th.premises, |$path), :$goal, :$loc);
        }

        # 3. main goal(s), with guidance
        my $proof = self.proof-for($ti);
        # a law over lists usually needs structural induction: the direct
        # attempt gets a short time budget before induction is tried
        my $direct-timeout = $th.params.first(*.type.name eq 'List') && !$proof
            ?? ($!engine.limits.timeout min 3) !! Real;
        # loops (folds) in the definitions: their generalization and bound
        # lemmas (proved by induction, cached) are facts for the direct
        # attempt too -- a fold over an Array's List has no list parameter
        # to induct on
        my @fold-facts = self.accumulator-lemmas(@deps);
        my $main = Goal.new(:id(gid('main')), :kind<main>, :description('premises imply the conclusion'),
            :@vars, :hyps($th.premises), :goal($th.conclusion), :loc($ti.decl.loc), :facts(()), :extra-auto(@fold-facts), :timeout($direct-timeout),
            :exploratory($direct-timeout.defined));
        my @goals;
        my $strategy = 'automatic';
        if $proof {
            my $r = try self!apply-guidance($ti, $proof, $main, @used-theorems);
            if $! {
                my $e = $!;
                my $msg = $e ~~ CircularError ?? $e.message !! $e.message;
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status<ERROR>, :loc($ti.decl.loc), :@outcomes,
                    :definitions(@deps), :exported($ti.decl.exported),
                    :diagnostics(Diagnostic.new(:code<invalid-proof>, :message("invalid proof guidance: $msg"), :loc($proof.loc))));
            }
            @goals = $r<goals>.list;
            $strategy = $r<strategy>;
        } else {
            @goals = $main;
        }
        # facts for automatic selection
        $!engine.library.splice(0, *, self.visible-facts($ti));

        my $refuted;
        for |@safety-goals, |@goals -> $g {
            last if @outcomes >= $!engine.limits.max-obligations;
            my $o = $!engine.discharge($g, :confirm(-> $x { so self!validate($ti, $x, $g, :!reproduce)<confirmed> }));
            if $o.status eq 'REFUTED' {
                my $cx = self!validate($ti, $o, $g);
                if $cx<confirmed> {
                    @outcomes.push: $o;
                    $refuted = $cx;
                    last;
                }
                # spurious model: not a counterexample of the law
                my $at = $o.model.sort(*.key).map({ "\${.key} = {.value.raku}" }).join(', ');
                my $why = $g.kind eq 'main'
                    ?? "the solver's model ($at) is not a counterexample of the law ({$cx<why>}): "
                       ~ "the obligation could not be decided with the available definitions and facts"
                    !! $g.kind eq 'safety'
                    ?? "this failure-freedom obligation fails at $at, but no actual failure is confirmed there ({$cx<why>})"
                    !! "this obligation fails at $at, but the law itself does not ({$cx<why>}): the proof step is at fault";
                $o = Outcome.new(:status<UNKNOWN>, :goal($g), :model($o.model), :time($o.time), :strategies($o.strategies),
                    :detail($why), :smt($o.smt));
            }
            @outcomes.push: $o;
            @used-theorems.append: $o.used-facts;
        }
        # 4. automatic induction when the direct attempt failed
        if !$refuted && !$proof && @outcomes.first({ .goal.kind eq 'main' && .status ne 'PROVEN' }) {
            my $ind = self!auto-induction($ti, $main, @deps);
            if $ind {
                my @kept = @outcomes.grep({ .goal.kind ne 'main' });
                my $all = $ind<outcomes>.list.all.status eq 'PROVEN';
                if $all {
                    @outcomes = (|@kept, |$ind<outcomes>);
                    $strategy = "induction on \${$ind<var>} (automatic)";
                    @used-theorems.append: $ind<outcomes>.map(*.used-facts).flat;
                } else {
                    # keep the induction attempt's outcomes for explanation
                    @outcomes.append: $ind<outcomes>.list;
                    @diag.push: Diagnostic.new(:severity<note>, :code<auto-induction>,
                        :message("automatic induction on \${$ind<var>} was attempted and did not close all obligations"));
                }
            }
        }
        my $status;
        if $refuted { $status = 'REFUTED' }
        elsif @outcomes.all.status eq 'PROVEN' | 'SATISFIABLE' { $status = 'PROVEN' }
        elsif @outcomes.first(*.status eq 'TIMEOUT') { $status = 'TIMEOUT' }
        elsif @outcomes.first(*.status eq 'ERROR') { $status = 'ERROR' }
        elsif @outcomes.first(*.status eq 'CANCELLED') { $status = 'CANCELLED' }
        else { $status = 'UNKNOWN' }
        if $status ne 'PROVEN' && $status ne 'REFUTED' {
            for @outcomes.grep(*.status ne 'PROVEN' | 'SATISFIABLE') -> $o {
                @diag.push: Diagnostic.new(:code<unresolved>, :loc($o.goal.loc),
                    :message("{$o.goal.kind} obligation not established ({$o.status}): {$o.goal.description}"
                             ~ ($o.detail ?? " — {$o.detail}" !! '')));
            }
        }
        # a user-written Lean proof (proofs/*.lean), when the solver did not prove the law
        if $status ne 'PROVEN' && $!use-lean && self!lean-files {
            my %l = self!lean-proof($ti);
            if %l<proof> -> %p {
                if $refuted {
                    return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status<ERROR>, :loc($ti.decl.loc), :@outcomes,
                        :counterexample($refuted), :definitions(@deps), :exported($ti.decl.exported),
                        :diagnostics(|@diag, Diagnostic.new(:code<lean-inconsistent>, :message(
                            "the Lean theorem {%p<theorem>} ({%p<file>}) proves this law, but the counterexample is confirmed against "
                            ~ "the implementation: Laws::Lean's translation of the law (or the semantic foundation) is wrong. Please report this."))));
                }
                return TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :status<PROVEN>, :loc($ti.decl.loc),
                    :strategy("lean: theorem {%p<theorem>} in proofs/{%p<file>}"), :trust<lean>, :definitions(@deps),
                    :theorems(%p<hyps>.list.sort), :exported($ti.decl.exported),
                    :diagnostics(Diagnostic.new(:severity<note>, :code<lean-proof>, :loc($ti.decl.loc), :message(
                        "proved in Lean by {%p<theorem>} (proofs/{%p<file>}): every declaration was re-checked by the Lean kernel, "
                        ~ "axioms are standard; the statement is Laws::Lean's translation of the law"
                        ~ (%p<hyps> ?? ", assuming the PROVEN laws {%p<hyps>.join(', ')}" !! '')))));
            }
            @diag.push: Diagnostic.new(:severity<note>, :code<lean-proof>, :message($_), :loc($ti.decl.loc)) for %l<notes>.list;
        }
        my $trust = @used-theorems.unique.first({ (%!results{$_} // next).trust.contains('lean') }) ?? 'solver+lean' !! 'solver';
        my $res = TheoremResult.new(:identity($ti.identity), :kind($ti.kind), :$status, :$strategy, :loc($ti.decl.loc),
            :@outcomes, :counterexample($refuted // {}), :diagnostics(@diag), :definitions(@deps),
            :theorems(@used-theorems.unique.sort), :exported($ti.decl.exported), :$trust);
        # results resting on a Lean proof are not cached (the cache key does not cover proofs/*.lean)
        &!cache-store($ti.identity, $key, $res) if &!cache-store && $key.defined && $trust eq 'solver';
        $res
    }

    # ------------------------------------------------- Lean proofs ----

    #| The project's proofs/*.lean files.
    method !lean-files(--> List) {
        my $d = $!project.root.add('proofs');
        $d.d ?? $d.dir(:test(*.ends-with('.lean'))).sort.List !! ()
    }

    #| A checked Lean proof of a law whose hypotheses (other laws) are all
    #| PROVEN: %( proof => %(theorem, file, hyps) ) or %( notes => [why not] ).
    method !lean-proof(TheoremInfo $ti --> Hash) {
        my $id = $ti.identity;
        without $!lean-checked {
            my @ths = $!project.theorems.values.grep(*.theorem).map(*.theorem).sort(*.identity);
            my $x = Exporter.new(:defs(self.defs), :measure(-> $d {
                my %a = self.admissibility($d);
                %a<status> eq 'PROVEN' ?? %a<measure> !! Nil
            }));
            $!lean-checked = check-lean-proofs($x, @ths, self!lean-files);
        }
        my $lp = $!lean-checked;
        my @notes;
        with $lp.unavailable { return %( notes => ["proofs/*.lean not checked: $_"] ) }
        my @cands = ($lp.proves{$id} // ()).list;
        unless @cands {
            @notes.push: "no Lean statement for this law: {$_}" with $lp.unstated{$id};
            @notes.push: "proofs/$_: {$lp.problems{$_}.join('; ')}" for $lp.problems.keys.sort;
            return %( :@notes );
        }
        for @cands -> %c {
            my @open;
            for %c<hyps>.list -> $h {
                if $h eq $id { @open.push: "$h (itself)"; next }
                my $r = try self.verify($h);
                @open.push: "$h ({$r ?? $r.status !! 'circular dependency'})" unless $r && $r.status eq 'PROVEN';
            }
            return %( proof => %c ) unless @open;
            @notes.push: "the Lean theorem {%c<theorem>} ({%c<file>}) assumes laws that are not PROVEN: {@open.join(', ')}";
        }
        %( :@notes )
    }

    # ------------------------------------------------- counterexamples ----

    #| Validate a solver model by exact evaluation of the law; only a
    #| confirmed evaluation makes a counterexample.
    method !validate(TheoremInfo $ti, Outcome $o, Goal $g, Bool :$reproduce = True --> Hash) {
        my $th = $ti.theorem;
        my %m = $o.model;
        my @names = $th.vars.map(*.name);
        # induction step goals bind the induction variable to the step value
        my %vals;
        for @names -> $nm {
            return %( :!confirmed, :why("model has no value for \$$nm") ) unless %m{$nm}:exists;
            %vals{$nm} = %m{$nm};
        }
        my $ev = Evaluator.new(:defs(self.defs));
        my $prem = $ev.run({ $ev.prop(p-and(|$th.premises), %vals) });
        return %( :!confirmed, :why("premises do not evaluate to True ({$prem.gist})") ) unless $prem ~~ Bool && $prem;
        my $c = $ev.run({ $ev.prop($th.conclusion, %vals) });
        my %cx = values => %vals.Map, law => $ti.identity, expected => $ti.decl.body.trim.subst(/\s+/, ' ', :g),
                 location => $ti.decl.loc.Hash, obligation => $g.kind;
        given $c {
            when Fail {
                return %( :!confirmed, :why("the evaluation leaves the modelled semantics: {$c.reason}") ) if $c.unmodelled;
                %cx<evaluated> = $c.gist; %cx<failure> = $c.reason;
                %cx<implementation-location> = $c.loc.Hash if $c.loc;
            }
            when Bool {
                return %( :!confirmed, :why('the law evaluates to True at these values') ) if $c;
                %cx<evaluated> = 'False';
            }
            default { return %( :!confirmed, :why($c.gist) ) }
        }
        %cx<confirmed> = True;
        %cx<confirmation> = 'exact evaluation under foundation ' ~ Laws::Semantics::VERSION;
        %cx<reproduction> = !$reproduce ?? 'not attempted' !! &!reproduce ?? &!reproduce($ti, %vals) !! 'not attempted';
        %cx
    }

    # ------------------------------------------------------ admissibility ----

    #| Termination and failure-freedom of a recursive definition.
    method admissibility(Str $id --> Hash) {
        return %!admissible{$id} if %!admissible{$id}:exists;
        my %defs = self.defs;
        my $d = %defs{$id};
        my @outcomes;
        # mutual recursion is not supported
        for $d.callees -> $c {
            next if $c eq $id;
            my %seen; my @q = $c;
            while @q {
                my $x = @q.shift; next if %seen{$x}++;
                if $x eq $id {
                    return %!admissible{$id} = %( :status<UNSUPPORTED>, :outcomes([]),
                        :detail("$id is mutually recursive with $c"), :capability('mutual recursion termination') );
                }
                with %defs{$x} { @q.append: .callees }
            }
            if %defs{$c} && %defs{$c}.recursive {
                my $a = self.admissibility($c);
                return %!admissible{$id} = %( :status($a<status>), :outcomes($a<outcomes>), :detail("depends on $c: {$a<detail>}") )
                    if $a<status> ne 'PROVEN';
            }
        }
        my @vars = $d.params.map(*.var);
        my @pre = $d.params.map({ |.premises });
        # recursive call sites with path conditions
        my @sites;
        my sub sites(Laws::IR::Expr $e, @path) {
            given $e {
                when Laws::IR::Call {
                    sites($_, @path) for $e.args;
                    @sites.push: [$e, @path.List] if $e.fn eq $id;
                }
                when Laws::IR::If {
                    sites($e.cond, @path);
                    sites($e.then, [|@path, p-holds($e.cond)]);
                    sites($e.else, [|@path, p-not(p-holds($e.cond))]);
                }
                when Laws::IR::Prim {
                    if $e.op eq 'bool.and' { sites($e.args[0], @path); sites($e.args[1], [|@path, p-holds($e.args[0])]) }
                    elsif $e.op eq 'bool.or' { sites($e.args[0], @path); sites($e.args[1], [|@path, p-not(p-holds($e.args[0]))]) }
                    else { sites($_, @path) for $e.args }
                }
                when Laws::IR::Let { sites($e.value, @path); sites(substitute($e.body, %($e.var.name => $e.value)), @path) }
                default { }
            }
        }
        sites($d.body, []);
        # induction hypothesis for the body: recursive results satisfy the
        # return constraint (valid by well-founded induction once
        # termination is established below)
        my @rec-hyps = @sites.map(-> [$c, $p] {
            my %s = $d.params.map(*.name) Z=> $c.args;
            p-implies(p-and(|@pre.map({ substitute($_, %s) })), p-and(|$d.result-premises.map({ substitute($_, %(result => $c)) })))
        }).grep(* !~~ Laws::IR::PTrue);
        my $n = 0;
        # failure-freedom of the body (including argument constraints of recursive calls)
        my @goals;
        for safety-obligations($d.body, %defs) -> [$path, $goal, $desc, $loc, $qv] {
            @goals.push: Goal.new(:id("$id#body-safety-{++$n}"), :kind<definition-safety>, :description("in $id: $desc"),
                :vars(|@vars, |$qv), :hyps(|@pre, |@rec-hyps, |$path), :$goal, :$loc, :!auto-facts);
        }
        for $d.result-premises -> $rp {
            @goals.push: Goal.new(:id("$id#result-{++$n}"), :kind<definition-result>,
                :description("result of $id satisfies its return constraint"),
                :@vars, :hyps(|@pre, |@rec-hyps), :goal(substitute($rp, %(result => $d.body))), :loc($d.loc), :!auto-facts);
        }
        for @goals -> $g {
            my $o = $!engine.discharge($g);
            @outcomes.push: $o;
            if $o.status ne 'PROVEN' {
                return %!admissible{$id} = %( :status($o.status eq 'TIMEOUT' ?? 'TIMEOUT' !! 'UNKNOWN'), :@outcomes,
                    :detail("{$g.description}: {$o.status}") );
            }
        }
        # termination: find a parameter that decreases and stays >= 0
        # (an Int parameter), or a list parameter whose number of elements
        # decreases (elems is a natural number, so this is well-founded)
        my @int-params = $d.params.grep({ .type.same(I) || .type.name eq 'List' });
        my $chosen;
        MEASURE: for @int-params -> $prm {
            my $idx = $d.params.first(*.name eq $prm.name, :k);
            my @mo;
            for @sites -> [$c, $path] {
                my $arg = $c.args[$idx];
                my ($dec, $what);
                if $prm.type.name eq 'List' {
                    my $el = list-op('elems', $prm.type.params[0]);
                    $dec = p-holds(Laws::IR::Prim.new(:op<int.lt>, :type(B), :args(ir-prim($el, I, $arg), ir-prim($el, I, $prm.var))));
                    $what = "\${$prm.name}.elems (arg.elems < \${$prm.name}.elems)";
                } else {
                    $dec = p-and(
                        p-holds(Laws::IR::Prim.new(:op<int.ge>, :type(B), :args($arg, ir-int(0)))),
                        p-holds(Laws::IR::Prim.new(:op<int.lt>, :type(B), :args($arg, $prm.var))));
                    $what = "\${$prm.name} (0 <= arg < \${$prm.name})";
                }
                my $o = $!engine.discharge(Goal.new(:id("$id#termination-{++$n}"), :kind<termination>,
                    :description("recursive call {$c.Str} at {$c.loc} decreases measure $what"),
                    :@vars, :hyps(|@pre, |$path), :goal($dec), :loc($c.loc), :!auto-facts));
                @mo.push: $o;
                next MEASURE unless $o.status eq 'PROVEN';
            }
            @outcomes.append: @mo;
            $chosen = $prm.name;
            last;
        }
        # lexicographic pairs (M9): at every call
        #   (0 <= a1 < p1)  or  (a1 == p1 and 0 <= a2 < p2)
        # This order is well-founded on Z x Z: the first component can change
        # only into the naturals, decreasing, so it changes finitely often,
        # and between changes the second component decreases in the naturals.
        # A list component is measured by its .elems.
        my $lex;
        unless $chosen.defined {
            my sub m($prm, $x) {
                $prm.type.name eq 'List' ?? ir-prim(list-op('elems', $prm.type.params[0]), I, $x) !! $x
            }
            my sub lt0($a, $b) { p-and(p-holds(ir-prim('int.ge', B, $a, ir-int(0))), p-holds(ir-prim('int.lt', B, $a, $b))) }
            LEX: for @int-params -> $p1 {
                for @int-params.grep(* !=== $p1) -> $p2 {
                    my $i1 = $d.params.first(*.name eq $p1.name, :k);
                    my $i2 = $d.params.first(*.name eq $p2.name, :k);
                    my @mo;
                    my $ok = True;
                    for @sites -> [$c, $path] {
                        my ($a1, $a2) = m($p1, $c.args[$i1]), m($p2, $c.args[$i2]);
                        my ($v1, $v2) = m($p1, $p1.var), m($p2, $p2.var);
                        my $dec = p-or(lt0($a1, $v1), p-and(p-holds(ir-prim('int.eq', B, $a1, $v1)), lt0($a2, $v2)));
                        my $o = $!engine.discharge(Goal.new(:id("$id#termination-{++$n}"), :kind<termination>,
                            :description("recursive call {$c.Str} at {$c.loc} decreases the lexicographic measure (\${$p1.name}, \${$p2.name})"),
                            :@vars, :hyps(|@pre, |$path), :goal($dec), :loc($c.loc), :!auto-facts));
                        @mo.push: $o;
                        unless $o.status eq 'PROVEN' { $ok = False; last }
                    }
                    if $ok {
                        @outcomes.append: @mo;
                        $lex = ($p1, $p2);
                        last LEX;
                    }
                }
            }
        }
        if $lex {
            my sub mt($p) { "\$" ~ $p.name ~ ($p.type.name eq 'List' ?? '.elems' !! '') }
            return %!admissible{$id} = %( :status<PROVEN>, :@outcomes, :measure($lex.map(*.name).join(',')),
                :detail("terminates by the lexicographic measure ({mt($lex[0])}, {mt($lex[1])})") );
        }
        unless $chosen.defined {
            return %!admissible{$id} = %( :status<UNKNOWN>, :@outcomes,
                :detail("no well-founded measure found: no integer parameter decreases (staying >= 0), no list parameter gets shorter, and no lexicographic pair of them decreases at every recursive call"),
                :capability('user-supplied termination measures') );
        }
        my $mtype = $d.params.first(*.name eq $chosen).type;
        %!admissible{$id} = %( :status<PROVEN>, :@outcomes, :measure($chosen),
            :detail("terminates by measure \$" ~ $chosen ~ ($mtype.name eq 'List' ?? '.elems' !! '')) )
    }

    # ------------------------------------------------------------ guidance ----

    method !step-expr(TheoremInfo $ti, Str $mangled, Laws::IR::Theorem $th --> Hash) {
        my $pu = $!project.proof-units{$ti.unit};
        my %e = $pu.step-exprs{$mangled} // die "proof step expression missing";
        die (%e<problem> ?? %e<problem>.message !! "proof step expression could not be analysed") unless %e<ir>;
        my %s = %e<ir><params>.list.map(*.name) Z=> $th.vars;
        %( prop => (%e<ir><prop> ?? substitute(%e<ir><prop>, %s) !! Nil),
           expr => (%e<ir><expr> ?? substitute(%e<ir><expr>, %s) !! Nil), loc => %e<loc> )
    }

    method !apply-guidance(TheoremInfo $ti, $proof, Goal $main, @used --> Hash) {
        my $th = $ti.theorem;
        my @strategy;
        my $cnt = 0;
        my sub sub-goal(Goal $g, *%c) { $g.clone(:id("{$ti.identity}#{%c<kind> // $g.kind}-{++$cnt}"), |%c) }
        my sub run(@steps, Goal $g --> List) {
            my $cur = $g;
            my @out;
            for @steps.kv -> $k, $s {
                given $s.tactic {
                    when 'using' {
                        my @facts;
                        for $s.names -> $nm {
                            my $other = self.resolve-theorem($nm, $ti)
                                // die "using &$nm: no such law or lemma visible from {$ti.unit} (exported laws of imported units, or theorems of the same unit)";
                            die "using &$nm: a proof may not use its own target" if $other.identity eq $ti.identity;
                            my $r = self.verify($other.identity);
                            die "using &$nm: {$other.identity} is not established ({$r.status})" unless $r.established;
                            @facts.push: self.fact($other);
                            @used.push: $other.identity;
                        }
                        $cur = $cur.clone(:facts(|$cur.facts, |@facts));
                        @strategy.push: 'using';
                    }
                    when 'unfold' {
                        my %defs = self.defs;
                        my %extra = $cur.extra-unfold;
                        for $s.names -> $nm {
                            my $id = %defs.keys.first({ $_ eq $nm || .ends-with("::$nm") })
                                // die "unfold &$nm: no supported definition named $nm";
                            %extra{$id} = (%extra{$id} // 0) + 1;
                        }
                        $cur = $cur.clone(:extra-unfold(%extra));
                        @strategy.push: 'unfold';
                    }
                    when 'simplify' { @strategy.push: 'simplify' }
                    when 'by-contradiction' {
                        # proof by contradiction (classical): assume the
                        # negation of the goal; what remains is to derive
                        # false (by `have` steps and the solver)
                        die "by-contradiction: the goal is already false" if $cur.goal ~~ Laws::IR::PFalse;
                        $cur = $cur.clone(:hyps(|$cur.hyps, p-not($cur.goal)), :goal(Laws::IR::PFalse.new));
                        @strategy.push: 'by-contradiction';
                    }
                    when 'contradiction' {
                        $cur = sub-goal($cur, :goal(Laws::IR::PFalse.new), :kind<contradiction>,
                            :description("the hypotheses are contradictory (case impossible)"));
                        @strategy.push: 'contradiction';
                    }
                    when 'have' {
                        for $s.expr-subs -> $m {
                            my $e = self!step-expr($ti, $m, $th);
                            die "have: expected a proposition, got a term" without $e<prop>;
                            @out.push: sub-goal($cur, :goal($e<prop>), :kind<have>, :description("intermediate proposition: {$e<prop>.Str}"), :loc($s.loc));
                            for safety-obligations($e<prop>, self.defs) -> [$path, $goal, $desc, $loc, $qv] {
                                @out.push: sub-goal($cur, :hyps(|$cur.hyps, |$path), :$goal, :kind<safety>, :description($desc), :$loc);
                            }
                            $cur = $cur.clone(:hyps(|$cur.hyps, $e<prop>));
                        }
                        @strategy.push: 'have';
                    }
                    when 'cases' {
                        my @cases = $s.expr-subs.map({ self!step-expr($ti, $_, $th)<prop> // die "cases: every case must be a proposition" });
                        @cases.push: p-not(@cases[0]) if @cases == 1;
                        @out.push: sub-goal($cur, :goal(p-or(|@cases)), :kind<cases-exhaustive>,
                            :description('the cases cover every possibility'), :loc($s.loc));
                        my @rest = @steps[$k + 1 .. *];
                        for @cases.kv -> $ci, $c {
                            my $cg = sub-goal($cur, :hyps(|$cur.hyps, $c), :kind<case>, :description("case {$ci + 1}: {$c.Str}"));
                            @out.append: run(@rest, $cg);
                        }
                        @strategy.push: 'cases';
                        return @out.List;
                    }
                    when 'witness' {
                        my $goal = $cur.goal;
                        die "witness: the goal is not an existential proposition" unless $goal ~~ Laws::IR::Exists;
                        my @w = $s.expr-subs.map({ self!step-expr($ti, $_, $th)<expr> });
                        die "witness: expected {$goal.vars.elems} witness value(s), got {@w.elems}" unless @w == $goal.vars;
                        for (@w Z $goal.vars) -> ($w, $v) {
                            die "witness: a witness must be an expression of type {$v.type}" unless $w && $w.type.same($v.type);
                        }
                        my %s = $goal.vars.map(*.name) Z=> @w;
                        my $inst = substitute($goal.body, %s);
                        for safety-obligations(p-and(|@w.map({ p-holds(ir-eq($_, $_)) })), self.defs) -> [$path, $g2, $desc, $loc, $qv] {
                            @out.push: sub-goal($cur, :hyps(|$cur.hyps, |$path), :goal($g2), :kind<safety>, :description("witness: $desc"), :$loc);
                        }
                        $cur = sub-goal($cur, :goal($inst), :kind<witness>, :description("the witness satisfies the existential body"));
                        @strategy.push: 'witness';
                    }
                    when 'rewrite' {
                        for $s.names -> $nm {
                            my $other = self.resolve-theorem($nm, $ti) // die "rewrite &$nm: no such theorem visible";
                            die "rewrite &$nm: a proof may not use its own target" if $other.identity eq $ti.identity;
                            my $r = self.verify($other.identity);
                            die "rewrite &$nm: {$other.identity} is not established ({$r.status})" unless $r.established;
                            my %rw = rewrite-goal($cur, $other.theorem, self.defs, $!engine.limits.max-rewrites)
                                // die "rewrite &$nm: its left-hand side does not occur in the goal";
                            @out.append: %rw<side>.map({ sub-goal($cur, :goal($_), :kind<rewrite-premise>,
                                :description("premise of rewrite rule {$other.identity}")) });
                            $cur = sub-goal($cur, :goal(%rw<goal>), :kind<rewritten>, :description("goal after rewriting with {$other.identity}"));
                            @used.push: $other.identity;
                        }
                        @strategy.push: 'rewrite';
                    }
                    when 'induction' {
                        my %ind = self.induction-goals($ti, $cur, $s.var);
                        my @rest = @steps[$k + 1 .. *];
                        @out.push: %ind<domain>;
                        @out.append: run([|$s.base, |@rest], %ind<base>);
                        @out.append: run([|$s.step, |@rest], %ind<step>);
                        @strategy.push: "induction on \${$s.var}";
                        return @out.List;
                    }
                    default { die "unknown proof step {$s.tactic}" }
                }
            }
            @out.push: $cur;
            @out.List
        }
        my @goals = run($proof.steps, $main);
        %( goals => @goals, strategy => (@strategy ?? @strategy.unique.join(', ') !! 'automatic') )
    }

    #| Natural-number induction on parameter $var of the theorem:
    #|   domain:  P(x) => var >= 0
    #|   base:    P(x)[var:=0] => C(x)[var:=0]
    #|   step:    var >= 1, P(x), (P(x) => C(x))[var:=var-1]  =>  C(x)
    #| The hypothesis is only available in the step goal, and only for the
    #| predecessor.
    method induction-goals(TheoremInfo $ti, Goal $g, Str $var --> Hash) {
        my $th = $ti.theorem;
        my $v = $g.vars.first(*.name eq $var) // die "induction \$$var: no such variable in {$ti.identity}";
        return self.structural-induction-goals($ti, $g, $v) if $v.type.name eq 'List';
        die "induction \$$var: natural-number induction needs an Int variable (or structural induction an IntList / BoolList)" unless $v.type.same(I);
        my $zero = ir-int(0);
        my $pred = Laws::IR::Prim.new(:op<int.sub>, :type(I), :args($v, ir-int(1)));
        my $ge0 = p-holds(Laws::IR::Prim.new(:op<int.ge>, :type(B), :args($v, $zero)));
        my $ge1 = p-holds(Laws::IR::Prim.new(:op<int.ge>, :type(B), :args($v, ir-int(1))));
        my $hyps = p-and(|$g.hyps);
        my $ih = substitute(p-implies($hyps, $g.goal), %($var => $pred));
        my @others = $g.vars.grep(*.name ne $var);
        my $id = $ti.identity;
        %( domain => $g.clone(:id("$id#induction-domain-$var"), :kind<induction-domain>, :goal($ge0), :facts(()), :!auto-facts,
                        :description("\$$var ranges over the natural numbers (premises imply \$$var >= 0)")),
           base   => $g.clone(:id("$id#induction-base-$var"), :kind<induction-base>,
                        :hyps($g.hyps.map({ substitute($_, %($var => $zero)) })), :goal(normalize(substitute($g.goal, %($var => $zero)))),
                        :description("base case \$$var = 0")),
           # as in structural induction, the hypothesis holds for every
           # value of the other variables: P(n) = forall others. premises => goal
           # (needed when the recursion changes another argument, e.g. an accumulator)
           step   => $g.clone(:id("$id#induction-step-$var"), :kind<induction-step>,
                        :hyps(|$g.hyps, $ge1, $ih), :strong-hyps(@others ?? (Laws::IR::ForAll.new(:vars(@others), :body($ih)),) !! ()),
                        :description("step case: from \$$var - 1 to \$$var")) )
    }

    #| Structural induction over a finite list:
    #|   base  $xs = ()                       (premises => goal)
    #|   step  $xs = ($h, |$t), with the hypothesis for $t
    #| Every value of IntList / BoolList is a finite list, so the two cases
    #| cover the whole domain (no domain obligation is needed).  The step
    #| keeps $xs (equated to the cons) so that models report its value.
    method structural-induction-goals($ti, Goal $g, Laws::IR::Var $v --> Hash) {
        my $e = $v.type.params[0];
        my $var = $v.name;
        my $avoid = set $g.vars.map(*.name);
        my $h = Laws::IR::Var.new(:name(fresh-name($var ~ '_h', $avoid)), :type($e), :loc($v.loc));
        my $t = Laws::IR::Var.new(:name(fresh-name($var ~ '_t', $avoid ∪ set($h.name))), :type($v.type), :loc($v.loc));
        my $nil = ir-prim(list-op('nil', $e), $v.type);
        my $cons = ir-prim(list-op('cons', $e), $v.type, $h, $t);
        my $hyps = p-and(|$g.hyps);
        my $ih = substitute(p-implies($hyps, $g.goal), %($var => $t));
        # the hypothesis also holds for every value of the other variables
        # (the induction predicate is P(xs) = forall others. premises => goal)
        my @others = $g.vars.grep(*.name ne $var);
        my $ih-all = @others ?? Laws::IR::ForAll.new(:vars(@others), :body($ih)) !! Laws::IR::PTrue.new;
        my $id = $ti ~~ Str ?? $ti !! $ti.identity;
        # the cases substitute the constructor term for the variable, so
        # normalization can apply the defining equations of the foundation
        # functions (elems/append/at/drop/sum of a cons cell)
        my $bvars = $g.vars.grep(*.name ne $var).List;
        %( base => $g.clone(:id("$id#induction-base-$var"), :kind<induction-base>, :vars($bvars),
                        :hyps($g.hyps.map({ substitute($_, %($var => $nil)) })),
                        :goal(substitute($g.goal, %($var => $nil))), :description("base case \$$var = ()")),
           step => $g.clone(:id("$id#induction-step-$var"), :kind<induction-step>, :vars(|$bvars, $h, $t),
                        :hyps(|$g.hyps.map({ substitute($_, %($var => $cons)) }), $ih),
                        :goal(substitute($g.goal, %($var => $cons))), :strong-hyps(@others ?? ($ih-all,) !! ()),
                        :description("step case: from \$$var.tail to \$$var = (\${$h.name}, |\${$t.name})")) )
    }

    #| Accumulator generalization (M9).  A fold (a `for` loop accumulating
    #| into one variable) with a fixed initial value has an induction
    #| hypothesis too weak for its step case.  For each fold in the
    #| definitions relied on, and each associative operator with identity
    #| of its accumulator type, the lemma
    #|     forall caps, a, ys.  fold(ys, a) == a (op) fold(ys, identity)
    #| is proved by structural induction on ys (the hypothesis holding for
    #| every a).  Only proved lemmas are returned, as facts; their proofs are
    #| recorded with the foundation lemmas (for certificates).
    method accumulator-lemmas(@deps --> List) {
        my %defs = self.defs;
        my @folds;
        for @deps.unique -> $d {
            my $def = %defs{$d} // next;
            next unless $def ~~ Laws::IR::FunctionDef && $def.body.defined;
            walk($def.body, -> $x { @folds.push: $x if $x ~~ Laws::IR::Prim && $x.op.starts-with('list.fold:') && $x.args[0] ~~ Laws::IR::Lambda });
        }
        my @consts = (0,);
        for @deps.unique -> $d {
            my $def = %defs{$d} // next;
            next unless $def ~~ Laws::IR::FunctionDef && $def.body.defined;
            walk($def.body, -> $x { @consts.push: $x.value if $x ~~ Laws::IR::Const && $x.type.same(I) });
        }
        @consts = @consts.unique.head(4);
        my @facts;
        for @folds.unique(:as({ canonical($_.args[0]).Str ~ $_.op })) -> $f {
            my $key = $f.op ~ ' ' ~ canonical($f.args[0]).Str ~ ' ' ~ @consts.join(',');
            unless %!acc-lemmas{$key}:exists {
                %!acc-lemmas{$key} = [|self!prove-accumulator-lemma($f), |self!prove-bound-invariants($f, @consts)];
            }
            @facts.append: %!acc-lemmas{$key}.list;
        }
        @facts
    }

    #| Bound invariants of a fold over Int (M9): for a constant c,
    #|     forall caps, a, ys.  a >= c  =>  fold(ys, a) >= c      (and <=)
    #| proved by structural induction on ys (hypothesis for every a), with a
    #| short time budget per candidate.  A running maximum or a clamp keeps
    #| such a bound although it is no homomorphism.  Only proved lemmas are
    #| returned.
    method !prove-bound-invariants(Laws::IR::Prim $f, @consts --> List) {
        return () unless $f.type.same(Laws::IR::IntT);
        my $lam = $f.args[0];
        my $LT = $f.args[1].type;
        my %types;
        walk($lam, -> $x { %types{$x.name} //= $x.type if $x ~~ Laws::IR::Var });
        my @caps = free-vars($lam).keys.sort.map({ Laws::IR::Var.new(:name($_), :type(%types{$_})) });
        my $avoid = set(@caps.map(*.name));
        my $a  = Laws::IR::Var.new(:name(fresh-name('acc_g', $avoid)), :type(I));
        my $ys = Laws::IR::Var.new(:name(fresh-name('ys_g', $avoid)), :type($LT));
        my @out;
        for @consts -> $c {
            for <int.ge int.le> -> $rel {
                my $cc = ir-int($c);
                my $hyp = p-holds(ir-prim($rel, B, $a, $cc));
                my $concl = p-holds(ir-prim($rel, B, ir-prim($f.op, I, $lam, $ys, $a), $cc));
                my $name = "foundation::fold-bound:" ~ sha256-hex($f.op ~ ' ' ~ canonical($lam).Str ~ " $rel $c").substr(0, 12);
                my $g = Goal.new(:id($name), :kind<lemma>, :description("fold bound invariant ($rel $c)"),
                    :vars(|@caps, $a, $ys), :hyps($hyp), :goal($concl), :!auto-facts, :timeout(3));
                my %ind = self.structural-induction-goals($name, $g, $ys);
                my $ob = $!engine.discharge(%ind<base>);
                next unless $ob.status eq 'PROVEN';
                my $os = $!engine.discharge(%ind<step>);
                next unless $os.status eq 'PROVEN';
                $!engine.record-foundation($name, [$ob, $os]);
                my $prop = Laws::IR::ForAll.new(:vars(|@caps, $a, $ys), :body(p-implies($hyp, $concl)));
                @out.push: Fact.new(:identity($name), :$prop, :symbols(symbols-of($prop)));
            }
        }
        @out
    }

    method !prove-accumulator-lemma(Laws::IR::Prim $f) {
        my $lam = $f.args[0];
        my $LT = $f.args[1].type;
        my $A = $f.type;
        my %types;
        walk($lam, -> $x { %types{$x.name} //= $x.type if $x ~~ Laws::IR::Var });
        my @caps = free-vars($lam).keys.sort.map({ Laws::IR::Var.new(:name($_), :type(%types{$_})) });
        my $avoid = set(@caps.map(*.name));
        my $a  = Laws::IR::Var.new(:name(fresh-name('acc_g', $avoid)), :type($A));
        my $ys = Laws::IR::Var.new(:name(fresh-name('ys_g', $avoid)), :type($LT));
        my @cands = $A.same(Laws::IR::IntT)
            ?? (('int.add', Laws::IR::Const.new(:value(0), :type($A))), ('int.mul', Laws::IR::Const.new(:value(1), :type($A))))
            !! (('bool.and', Laws::IR::Const.new(:value(True), :type($A))), ('bool.or', Laws::IR::Const.new(:value(False), :type($A))));
        for @cands -> ($op, $id) {
            my $lhs = ir-prim($f.op, $A, $lam, $ys, $a);
            my $rhs = ir-prim($op, $A, $a, ir-prim($f.op, $A, $lam, $ys, $id));
            my $eq = ir-prim($A.same(Laws::IR::IntT) ?? 'int.eq' !! 'bool.eq', Laws::IR::BoolT, $lhs, $rhs);
            my $name = "foundation::accumulator:" ~ sha256-hex($f.op ~ ' ' ~ canonical($lam).Str ~ " $op").substr(0, 12);
            my $g = Goal.new(:id($name), :kind<lemma>, :description("accumulator generalization ($op)"),
                :vars(|@caps, $a, $ys), :goal(p-holds($eq)), :!auto-facts);
            my %ind = self.structural-induction-goals($name, $g, $ys);
            my $ob = $!engine.discharge(%ind<base>);
            next unless $ob.status eq 'PROVEN';
            my $os = $!engine.discharge(%ind<step>);
            next unless $os.status eq 'PROVEN';
            $!engine.record-foundation($name, [$ob, $os]);
            my $prop = Laws::IR::ForAll.new(:vars(|@caps, $a, $ys), :body(p-holds($eq)));
            return (Fact.new(:identity($name), :$prop, :symbols(symbols-of($prop))),);
        }
        ()
    }

    method !auto-induction(TheoremInfo $ti, Goal $main, @deps --> Hash) {
        my $th = $ti.theorem;
        my %defs = self.defs;
        my @lists = $th.params.grep({ .type.name eq 'List' });
        return Nil unless @lists || @deps.first({ %defs{$_}.recursive });
        my @cands = (|@lists, |$th.params.grep({ .type.same(I) && .premises })).head($!engine.limits.max-induction-vars);
        my @gen = self.accumulator-lemmas(@deps);
        for @cands -> $p {
            my %ind = self.induction-goals($ti, $main.clone(:timeout(Real), :!exploratory), $p.name);
            my @o;
            for %ind<domain base step>.grep(*.defined) -> $g0 {
                my $g = @gen && $p.type.name eq 'List' ?? $g0.clone(:facts(|$g0.facts, |@gen)) !! $g0;
                my $o = $!engine.discharge($g);
                @o.push: $o;
                last unless $o.status eq 'PROVEN';
            }
            return %( var => $p.name, outcomes => @o ) if @o.all.status eq 'PROVEN';
            return %( var => $p.name, outcomes => @o ) if $p === @cands[*-1];
        }
        Nil
    }
}

sub order-key(TheoremInfo $t) {
    ($t.kind eq 'lemma' ?? 0 !! 1, $t.decl.loc.file // '', $t.decl.loc.line // 0, $t.decl.loc.column // 0)
}

#| First-order matching of a theorem's equality (L == R) against the goal.
our sub rewrite-goal(Goal $g, Laws::IR::Theorem $t, %defs, Int $limit --> Hash) is export {
    my $c = $t.conclusion;
    return Nil unless $c ~~ Laws::IR::Holds && $c.expr ~~ Laws::IR::Prim && is-equality-op($c.expr.op);
    my ($lhs, $rhs) = $c.expr.args;
    my $pvars = set $t.vars.map(*.name);
    my sub match($pat, $term, %s --> Bool) {
        if $pat ~~ Laws::IR::Var && $pat.name ∈ $pvars {
            return %s{$pat.name}.Str eq $term.Str if %s{$pat.name}:exists;
            return False unless $pat.type.same($term.type);
            %s{$pat.name} = $term;
            return True;
        }
        return False unless $pat.WHAT === $term.WHAT;
        given $pat {
            when Laws::IR::Const { return $pat.value eqv $term.value }
            when Laws::IR::Var   { return $pat.name eq $term.name }
            when Laws::IR::Prim  { return False unless $pat.op eq $term.op }
            when Laws::IR::Call  { return False unless $pat.fn eq $term.fn }
        }
        my @a = $pat.children; my @b = $term.children;
        return False unless @a == @b;
        for @a Z @b -> ($x, $y) { return False unless match($x, $y, %s) }
        True
    }
    my %sigma; my $found = False; my $count = 0;
    my $new = transform($g.goal, -> $x {
        if !$found && $x ~~ Laws::IR::Expr {
            my %s;
            if match($lhs, $x, %s) && %s.keys.Set ⊇ $pvars { %sigma = %s; $found = True; $count++ }
        }
        $x
    });
    return Nil unless $found;
    my $inst-l = substitute($lhs, %sigma).Str;
    my $inst-r = substitute($rhs, %sigma);
    $new = transform($g.goal, -> $x { $x ~~ Laws::IR::Expr && $x.Str eq $inst-l ?? $inst-r !! $x });
    %( goal => $new, side => $t.premises.map({ substitute($_, %sigma) }).List )
}
