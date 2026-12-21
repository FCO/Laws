#| Automatic proof engine: turns goals into justified results.
#|
#| Strategies (all bounded by Limits):
#|   normalize      constant folding, let elimination      (equivalence-preserving)
#|   inline         unfold non-recursive definitions       (definitional equality)
#|   unfold         ground instances of the defining equations of admissible
#|                  recursive definitions                   (instances of an admitted axiom)
#|   select         relevant established theorems as hypotheses
#|   smt            refutation of hypotheses ∧ ¬goal by the solver
#| Induction, case analysis, witnesses, rewriting and lemmas are applied by
#| Laws::Verifier and produce further goals for this engine.  No strategy
#| marks anything proven without a solver UNSAT answer for a goal derived
#| by sound rules.
use Laws::IR;
use Laws::Semantics;
use Laws::Lower;
use Laws::Eval;
use SExpression;
use SMT::LIB;
use SMT::Backend;
use SMT::Solver;
use Laws::EGraph;

unit module Laws::ProofEngine;

class Limits is export {
    has Real $.timeout = 10;          #= seconds per solver query
    has Int  $.unfold-depth = 3;      #= rounds of recursive unfolding
    has Int  $.max-unfold-terms = 60; #= ground instances per query
    has Int  $.max-obligations = 400; #= per theorem
    has Int  $.max-solver-calls = 2000;
    has Int  $.max-theorems = 12;     #= automatically selected facts per query
    has Int  $.max-rewrites = 50;
    has Int  $.max-induction-vars = 3;
    method Hash() { %( :$!timeout, :$!unfold-depth, :$!max-unfold-terms, :$!max-obligations, :$!max-solver-calls,
                       :$!max-theorems, :$!max-rewrites, :$!max-induction-vars ) }
}

#| A fact usable as a hypothesis: an established theorem.
#| Symbols used for relevance filtering: the definitions a proposition
#| calls, plus the non-linear and division primitives it uses (facts about
#| multiplication are only relevant to goals that multiply).
our sub symbols-of($p --> Set) is export {
    my @s = dependencies($p).keys;
    walk($p, -> $x {
        if $x ~~ Laws::IR::Prim {
            @s.push($x.op) if $x.op eq any(<int.mul int.div int.mod int.divisible>);
            # collection operations (constructors and conversions are too
            # common to indicate relevance)
            @s.push($x.op) if $x.op.starts-with('list.') && !$x.op.starts-with(any(<list.nil list.cons list.seq-list list.eq>));
            @s.push($x.op) if $x.op.starts-with('hash.') && !$x.op.starts-with(any(<hash.empty hash.cons hash.eq>));
        }
    });
    set @s
}

class Fact is export {
    has Str  $.identity is required;
    has Laws::IR::Prop $.prop is required;   #= closed proposition
    has Set  $.symbols = set();              #= definitions it mentions (for relevance)
}

#| Something to establish: forall vars. hyps => goal.
class Goal is export {
    has Str  $.id is required;
    has Str  $.kind is required;
    has Str  $.description = '';
    has Laws::IR::Var  @.vars;
    has Laws::IR::Prop @.hyps;
    has Laws::IR::Prop $.goal is required;
    has Laws::IR::Loc  $.loc = Laws::IR::NOWHERE;
    has Fact @.facts;                         #= explicitly provided (using / IH are in hyps)
    has Bool $.auto-facts = True;
    has %.extra-unfold;                       #= identity => additional unfolding rounds
    has Bool $.satisfiability = False;        #= check SAT of hyps instead of validity
    has Real $.timeout;                       #= overrides Limits.timeout for this goal
    has Bool $.exploratory = False;           #= a quick direct attempt before induction: no subset search
    has Fact @.extra-auto;                    #= facts offered like selected ones (dropped in the attempt without facts)
    has Laws::IR::Prop @.strong-hyps;         #= further valid hypotheses, tried only if the goal fails without them
    method obligation(--> Laws::IR::Obligation) {
        Laws::IR::Obligation.new(:$!id, :$!kind, :$!description, :@!vars, :hypotheses(@!hyps), :$!goal, :$!loc,
            :expect-sat($!satisfiability))
    }
}

class Outcome is export {
    has Str $.status is required;      #= PROVEN REFUTED UNKNOWN TIMEOUT ERROR CANCELLED SATISFIABLE UNSATISFIABLE
    has Goal $.goal is required;
    has %.model;                       #= var name => value (raw solver model)
    has Str $.detail = '';
    has Duration $.time;
    has Str @.used-facts;              #= from the unsat core
    has Str @.strategies;
    has Str $.smt = '';                #= SMT-LIB text of the query (for dump-smt)
    method Hash() {
        %( id => $!goal.id, kind => $!goal.kind, description => $!goal.description, :$!status,
           location => $!goal.loc.Hash, time => ($!time // 0).Num.round(0.001),
           |(:model(%!model) if %!model), |(:$!detail if $!detail), used-facts => @!used-facts.List,
           strategies => @!strategies.List )
    }
}

class EngineError is Exception {
    has Str $.detail is required;
    method message() { "proof engine: $!detail" }
}

# ---------------------------------------------------------- normalization ----

#| Constant folding and let elimination.  Only folds primitives whose
#| precondition holds on the folded constants.
#| The defining equations of the foundation list functions, applied to
#| constructor terms (List.E = nil | cons): exactly the define-fun-rec
#| bodies of Laws::Semantics, so the rewrite does not change meaning.
#| Preconditions (index range, k >= 0) are separate safety obligations
#| derived before normalization.
sub list-step(Laws::IR::Prim $x) {
    my $op = $x.op;
    return $x unless $op.starts-with('list.');
    my ($fn, $en) = $op.substr(5).split(':');
    my @a = $x.args;
    my sub ctor($e, $name) { $e ~~ Laws::IR::Prim && $e.op.starts-with("list.$name:") }
    my sub mk($name, $type, *@args) { list-step(Laws::IR::Prim.new(:op("list.$name:$en"), :$type, :@args, :loc($x.loc))) }
    my sub ilit(Int $v) { Laws::IR::Const.new(:value($v), :type(Laws::IR::IntT), :loc($x.loc)) }
    given $fn {
        when 'elems' {
            return ilit(0) if ctor(@a[0], 'nil');
            return Laws::IR::Prim.new(:op<int.add>, :type(Laws::IR::IntT), :args(ilit(1), mk('elems', Laws::IR::IntT, @a[0].args[1])), :loc($x.loc))
                if ctor(@a[0], 'cons');
        }
        when 'append' {
            return @a[1] if ctor(@a[0], 'nil');
            return @a[0].clone(:args(@a[0].args[0], mk('append', $x.type, @a[0].args[1], @a[1]))) if ctor(@a[0], 'cons');
        }
        when 'sum' | 'product' {
            return ilit($fn eq 'sum' ?? 0 !! 1) if ctor(@a[0], 'nil');
            return Laws::IR::Prim.new(:op($fn eq 'sum' ?? 'int.add' !! 'int.mul'), :type(Laws::IR::IntT),
                :args(@a[0].args[0], mk($fn, Laws::IR::IntT, @a[0].args[1])), :loc($x.loc)) if ctor(@a[0], 'cons');
        }
        when 'at' {
            if ctor(@a[0], 'cons') && @a[1] ~~ Laws::IR::Const && @a[1].value >= 0 {
                return @a[1].value == 0 ?? @a[0].args[0] !! mk('at', $x.type, @a[0].args[1], ilit(@a[1].value - 1));
            }
        }
        when 'drop' {
            return @a[0] if @a[1] ~~ Laws::IR::Const && @a[1].value == 0;
            return mk('drop', $x.type, @a[0].args[1], ilit(@a[1].value - 1))
                if ctor(@a[0], 'cons') && @a[1] ~~ Laws::IR::Const && @a[1].value > 0;
        }
    }
    $x
}

our sub normalize($n) is export {
    transform($n, -> $x {
        given $x {
            when Laws::IR::Let { substitute($x.body, %($x.var.name => $x.value)) }
            when Laws::IR::Prim {
                # fold only scalar-valued primitives of constants (a
                # collection value stays a constructor term)
                if $x.args && $x.args.all ~~ Laws::IR::Const && $x.type.name eq 'Int' | 'Bool' {
                    my $v = eval-prim($x.op, $x.args.map(*.value).list);
                    $v.defined ?? Laws::IR::Const.new(:value($v), :type($x.type), :loc($x.loc)) !! $x
                } elsif $x.op eq 'int.sub' && $x.args[1] ~~ Laws::IR::Const && $x.args[0] ~~ Laws::IR::Prim
                        && $x.args[0].op eq 'int.add' && $x.args[0].args[1] ~~ Laws::IR::Const
                        && $x.args[0].args[1].value == $x.args[1].value {
                    $x.args[0].args[0]     # (a + c) - c  ==>  a
                } else { list-step($x) }
            }
            when Laws::IR::If {
                $x.cond ~~ Laws::IR::Const ?? ($x.cond.value ?? $x.then !! $x.else) !! $x
            }
            when Laws::IR::Holds {
                $x.expr ~~ Laws::IR::Const ?? ($x.expr.value ?? Laws::IR::PTrue.new !! Laws::IR::PFalse.new) !! $x
            }
            when Laws::IR::And { p-and(|$x.props) }
            when Laws::IR::Or  { p-or(|$x.props) }
            when Laws::IR::Not { $x.prop ~~ Laws::IR::PTrue ?? Laws::IR::PFalse.new !! $x.prop ~~ Laws::IR::PFalse ?? Laws::IR::PTrue.new !! $x }
            when Laws::IR::Implies {
                $x.left ~~ Laws::IR::PTrue ?? $x.right !! $x.left ~~ Laws::IR::PFalse || $x.right ~~ Laws::IR::PTrue ?? Laws::IR::PTrue.new !! $x
            }
            default { $x }
        }
    })
}

# ------------------------------------------------------------- inlining ----

#| Unfold calls to non-recursive definitions (capture-avoiding).
our sub inline($n, %defs, Int :$depth = 0) is export {
    die EngineError.new(:detail('definition inlining exceeded depth 64 (cyclic definitions?)')) if $depth > 64;
    transform($n, -> $x {
        if $x ~~ Laws::IR::Call && (%defs{$x.fn}:exists) && !%defs{$x.fn}.recursive {
            my $d = %defs{$x.fn};
            my %s = $d.params.map(*.name) Z=> $x.args;
            inline(substitute($d.body, %s), %defs, :depth($depth + 1))
        } else { $x }
    })
}

#| Recursive call terms in a node.
#| Calls under a lambda are skipped: they mention the lambda's bound
#| variables, so no ground instance of them exists (they stay opaque).
our sub recursive-calls($n, %defs --> List) is export {
    my %seen; my @out;
    my sub go($x) {
        return if $x ~~ Laws::IR::Lambda;
        if $x ~~ Laws::IR::Call && %defs{$x.fn} && %defs{$x.fn}.recursive {
            @out.push($x) unless %seen{$x.Str}++;
        }
        go($x.expr) if $x ~~ Laws::IR::Holds;
        go($_) for $x.children;
    }
    go($n);
    @out.List
}

#| Defining-equation instance for a recursive call term:
#|   P_f(args) => f(args) = body[args]   and   P_f(args) => R_f(f(args))
our sub unfolding-instance(Laws::IR::Call $c, %defs --> Laws::IR::Prop) is export {
    my $d = %defs{$c.fn};
    my %s = $d.params.map(*.name) Z=> $c.args;
    my @pre = $d.params.map({ |.premises }).map({ substitute($_, %s) });
    my $body = normalize(inline(substitute($d.body, %s), %defs));
    my $eq = p-holds(ir-eq($c, $body));
    my @post = $d.result-premises.map({ substitute($_, %(result => $c)) });
    p-implies(p-and(|@pre), p-and($eq, |@post))
}

# ---------------------------------------------------------------- engine ----

#| Accepts the commands of a query and does nothing: a dry attempt only
#| builds the query text.
my class DrySolver {
    method reset(*%) { }
    method scope(&b) { b() }
    method command(|) { }
    method declare(|) { }
    method assert(|) { }
}

class Engine is export {
    has %.defs;                         #= identity => FunctionDef (supported)
    has Limits $.limits = Limits.new;
    has $.solver;                       #= SMT::Solver, started lazily
    has Fact @.library;                 #= established theorems available for automatic selection
    has Fact @!foundation;              #= foundation lemmas proved by the engine itself (see !foundation-facts)
    has Bool $!foundation-ready = False;
    has Int $.solver-calls = 0;
    has Bool $.keep-smt = False;        #= keep SMT text on outcomes
    #| Replay hints: obligation id => the query a certificate records for
    #| it.  A hint is never evidence.  For a goal with a hint, the query is
    #| rebuilt (without solving) under the hint's fact set.  Only if the
    #| rebuilt text is identical to the hint is that query solved, here, by
    #| the local solver: it is then a query this engine itself poses for the
    #| goal, and the search over fact tiers is skipped.  Any mismatch or
    #| failure falls back to the normal search.
    has %.hints;
    has Int $.replayed = 0;             #= goals proved by replaying a hint
    has %!foundation-outcomes;          #= foundation lemma => [base, step] outcomes
    has Str $.solver-identity;
    has Lock $!lock = Lock.new;

    method !solver() {
        if !$!solver || !$!solver.alive {
            # z3 over a process (default), or z3-native (libz3 via NativeCall, opt-in)
            $!solver = SMT::Solver.new(:backend(%*ENV<LAWS_BACKEND> // 'z3'));
            $!solver.command(SMT::LIB::SetOption.new(:option<produce-unsat-cores>, :value(True)));
            $!solver.command(SMT::LIB::SetOption.new(:option<produce-models>, :value(True)));
            $!solver-identity = $!solver.identity;
        }
        $!solver
    }
    method solver-identity() { self!solver; $!solver-identity }
    method close() { $!solver.close if $!solver }

    method add-fact(Fact $f) { @!library.push($f) }
    #| The proofs (base and step outcomes) of the foundation lemmas proved so far.
    method foundation-outcomes(--> Hash) { %!foundation-outcomes }
    #| Record the proof of a derived foundation lemma (e.g. accumulator generalization).
    method record-foundation(Str $id, @outcomes) { %!foundation-outcomes{$id} = @outcomes.Array }

    #| Foundation lemmas: elementary consequences of the foundation's
    #| definitions, proved here by structural induction (base and step are
    #| ordinary solver queries) before they are used.  A lemma whose proof
    #| does not succeed is simply not available.
    method foundation-facts(--> List) {
        return @!foundation.List if $!foundation-ready;
        $!foundation-ready = True;
        for Laws::IR::IntT, Laws::IR::BoolT -> $e {
            my $LT = ListT($e);
            my $xs = Laws::IR::Var.new(:name<xs>, :type($LT));
            my $h = Laws::IR::Var.new(:name<h>, :type($e));
            my $t = Laws::IR::Var.new(:name<t>, :type($LT));
            my &nonneg = -> $v { p-holds(ir-prim('int.ge', Laws::IR::BoolT, ir-prim(list-op('elems', $e), Laws::IR::IntT, $v), ir-int(0))) };
            my $base = Goal.new(:id("foundation#elems-nonnegative:{$e.name}#base"), :kind<foundation>, :vars($xs,),
                :hyps(p-holds(ir-eq($xs, ir-prim(list-op('nil', $e), $LT))),), :goal(nonneg($xs)), :!auto-facts);
            my $step = Goal.new(:id("foundation#elems-nonnegative:{$e.name}#step"), :kind<foundation>, :vars($xs, $h, $t),
                :hyps(p-holds(ir-eq($xs, ir-prim(list-op('cons', $e), $LT, $h, $t))), nonneg($t)), :goal(nonneg($xs)), :!auto-facts);
            my $ob = self!attempt($base, :auto(()));
            next unless $ob.status eq 'PROVEN';
            my $os = self!attempt($step, :auto(()));
            next unless $os.status eq 'PROVEN';
            %!foundation-outcomes{"foundation::elems-nonnegative:{$e.name}"} = [$ob, $os];
            my $prop = Laws::IR::ForAll.new(:vars($xs,), :body(nonneg($xs)));
            @!foundation.push: Fact.new(:identity("foundation::elems-nonnegative:{$e.name}"), :$prop, :symbols(symbols-of($prop)));
        }
        @!foundation.List
    }

    #| Hash lemmas (M9): elementary properties of the sorted-pairs model of
    #| a hash (Laws::Semantics), each proved here by structural induction
    #| over the representation -- base: h = (), step: h = (k0 => v0, |t)
    #| with the hypothesis for t holding for every value of the other
    #| variables -- with the lemmas proved before it available.  A lemma
    #| whose proof does not succeed is not added.  Proved lemmas join the
    #| library like any theorem (selected by relevance), and their proofs
    #| are recorded with the foundation lemmas (for certificates).
    has %!hash-lemmas-ready;
    has Fact @!hash-facts;              #= proved hash lemmas (kept across theorems, unlike @!library)
    method !ensure-hash-lemmas(Set $syms) {
        for Laws::Semantics::HASH-TYPES -> $e {
            my $tag = ":{$e.name}";
            next if %!hash-lemmas-ready{$e.name};
            next unless $syms.keys.first({ .starts-with('hash.') && .ends-with($tag) });
            %!hash-lemmas-ready{$e.name} = True;
            self!prove-hash-lemmas($e);
        }
    }
    method !prove-hash-lemmas($e) {
        my ($Bt, $It, $St) = Laws::IR::BoolT, Laws::IR::IntT, Laws::IR::StrT;
        my $H = HashT($e);
        my sub hv($n) { Laws::IR::Var.new(:name($n), :type($H)) }
        my sub sv($n) { Laws::IR::Var.new(:name($n), :type($St)) }
        my sub vv($n) { Laws::IR::Var.new(:name($n), :type($e)) }
        my sub op($b, $t, *@a) { ir-prim(hash-op($b, $e), $t, |@a) }
        my sub set($h, $k, $v) { op('set', $H, $h, $k, $v) }
        my sub get($h, $k) { op('get', $e, $h, $k) }
        my sub ex($h, $k) { op('exists', $Bt, $h, $k) }
        my sub sorted($h) { p-holds(op('sorted', $Bt, $h)) }
        my sub eq($a, $b) { p-holds(ir-eq($a, $b)) }
        my sub ne($a, $b) { p-not(eq($a, $b)) }
        my ($h, $a, $b) = hv('h'), hv('a'), hv('b');
        my ($k, $j, $k1) = sv('k'), sv('j'), sv('k1');
        my ($v, $w, $v1) = vv('v'), vv('w'), vv('v1');
        # name, induction variable, other variables, premises, conclusion
        my $c = sv('c');
        my @lemmas =
            ('get-set', $h, ($k, $v), (), eq(get(set($h, $k, $v), $k), $v)),
            ('get-set-other', $h, ($k, $j, $v), (ne($j, $k),), eq(get(set($h, $k, $v), $j), get($h, $j))),
            ('exists-set', $h, ($k, $j, $v), (), eq(ex(set($h, $k, $v), $j), ir-prim('bool.or', $Bt, ir-eq($j, $k), ex($h, $j)))),
            ('elems-nonnegative', $h, (), (), p-holds(ir-prim('int.ge', $Bt, op('elems', $It, $h), ir-int(0)))),
            ('elems-set', $h, ($k, $v), (sorted($h),), eq(op('elems', $It, set($h, $k, $v)),
                Laws::IR::If.new(:cond(ex($h, $k)), :then(op('elems', $It, $h)), :else(ir-prim('int.add', $It, op('elems', $It, $h), ir-int(1))), :type($It)))),
            ('sorted-set', $h, ($k, $v), (sorted($h),), sorted(set($h, $k, $v))),
            ('set-set', $h, ($k, $v, $w), (), eq(set(set($h, $k, $v), $k, $w), set($h, $k, $w))),
            ('set-get', $h, ($k,), (sorted($h), p-holds(ex($h, $k))), eq(set($h, $k, get($h, $k)), $h)),
            ('keys-elems', $h, (), (), eq(ir-prim(list-op('elems', $St), $It, ir-prim(list-op('seq-list', $St), ListT($St), op('keys', SeqT($St), $h))), op('elems', $It, $h))),
            ('exists-merge', $b, ($a, $j), (), eq(ex(op('merge', $H, $a, $b), $j), ir-prim('bool.or', $Bt, ex($a, $j), ex($b, $j)))),
            ('get-merge', $b, ($a, $j), (sorted($b),), eq(get(op('merge', $H, $a, $b), $j),
                Laws::IR::If.new(:cond(ex($b, $j)), :then(get($b, $j)), :else(get($a, $j)), :type($e)))),
            ('sorted-merge', $b, ($a,), (sorted($a),), sorted(op('merge', $H, $a, $b))),
            # the step needs the order of k and j against the head key: it
            # is split into those cases (their coverage is a query too)
            # when both keys come after the head key, each side keeps the
            # head: those two unfoldings are separate obligations
            ('set-swap', $h, ($k, $j, $v, $w), (ne($j, $k),),
                eq(set(set($h, $k, $v), $j, $w), set(set($h, $j, $w), $k, $v)), ($k, $j),
                (set(set($h, $k, $v), $j, $w), set(set($h, $j, $w), $k, $v)));
        for @lemmas -> ($name, $x, @others, @pre, $concl, @split?, @peel?) {
            my $id = "foundation::hash-$name:{$e.name}";
            my $all = $x.defined ?? (|@others, $x).List !! @others.List;
            my $body = p-implies(p-and(|@pre), $concl);
            without $x {
                my $o = self.discharge(Goal.new(:id($id), :kind<foundation>, :vars(@others), :hyps(@pre), :goal($concl), :description($name)));
                note "[laws-trace] hash lemma $name:{$e.name} {$o.status}" if %*ENV<LAWS_TRACE>;
                next unless $o.status eq 'PROVEN';
                %!foundation-outcomes{$id} = [$o];
                my $prop = Laws::IR::ForAll.new(:vars(@$all), :body($body));
                @!hash-facts.push(Fact.new(:identity($id), :$prop, :symbols(CORE::set('str.lt', 'str.le'))));
                next;
            }
            my ($k0, $v0, $t) = sv('k0'), vv('v0'), hv('t');
            my $cons = op('cons', $H, $k0, $v0, $t);
            my $empty = op('empty', $H);
            my $ih = substitute($body, %($x.name => $t));
            my $ih-all = @others ?? Laws::IR::ForAll.new(:vars(@others), :body($ih)) !! $ih;
            my $base = Goal.new(:id("$id#base"), :kind<foundation>, :vars(@others), :hyps(@pre.map({ substitute($_, %($x.name => $empty)) })),
                :goal(substitute($concl, %($x.name => $empty))), :description("$name: base case"));
            my $step = Goal.new(:id("$id#step"), :kind<foundation>, :vars(|@others, $k0, $v0, $t),
                :hyps(|@pre.map({ substitute($_, %($x.name => $cons)) }), $ih-all),
                :goal(substitute($concl, %($x.name => $cons))), :description("$name: step case"));
            my $ob = self.discharge($base);
            note "[laws-trace] hash lemma $name:{$e.name} base {$ob.status}" if %*ENV<LAWS_TRACE>;
            next unless $ob.status eq 'PROVEN';
            my @steps;
            if @split {
                # one step goal per order of each split key against k0
                my sub orders($s) {
                    (p-holds(ir-prim('str.lt', $Bt, $s, $k0)), eq($s, $k0), p-holds(ir-prim('str.lt', $Bt, $k0, $s)))
                }
                my @cases = [X] @split.map({ orders($_).List });
                @cases = @cases.map({ $_ ~~ Positional ?? .List !! ($_,) });
                # if a case is not proved, it is tried again with the
                # instance of the induction hypothesis at the same keys and
                # values (a consequence of it), so that the solver need not
                # find that instantiation
                for @cases.kv -> $i, @c {
                    my @haves;
                    my @after = @split.map(-> $s { p-holds(ir-prim('str.lt', $Bt, $k0, $s)) });
                    my $all-after = @peel && @c == @after;
                    for ^@c -> $ci { $all-after = False unless @c[$ci] eqv @after[$ci] }
                    if $all-after {
                        for @peel.kv -> $pn, $side {
                            my $g = eq(substitute($side, %($x.name => $cons)), op('cons', $H, $k0, $v0, substitute($side, %($x.name => $t))));
                            @haves.push: $g;
                            @steps.push: Goal.new(:id("$id#step-{$i}-head-{$pn}"), :kind<foundation>, :vars($step.vars), :hyps(@c),
                                :goal($g), :description("$name: step case {$i + 1}, the head key is kept"));
                        }
                    }
                    @steps.push: $step.clone(:id("$id#step-$i"), :hyps(|$step.hyps, |@c, |@haves), :strong-hyps($ih), :description("$name: step case {$i + 1}"));
                }
                # the cases cover every order (a total order on strings)
                @steps.push: Goal.new(:id("$id#cover"), :kind<foundation>, :vars(|@split, $k0),
                    :goal(p-and(|@split.map(-> $s { p-or(|orders($s)) }))), :description("$name: the cases are exhaustive"));
            }
            else { @steps.push: $step }
            my @os;
            for @steps -> $sg {
                my $os = self.discharge($sg);
                note "[laws-trace] hash lemma $name:{$e.name} {$sg.id.split('#').tail} {$os.status}" if %*ENV<LAWS_TRACE>;
                last unless $os.status eq 'PROVEN';
                @os.push: $os;
            }
            next unless @os == @steps;
            %!foundation-outcomes{$id} = [$ob, |@os];
            my $prop = Laws::IR::ForAll.new(:vars(@$all), :body($body));
            @!hash-facts.push(Fact.new(:identity($id), :$prop, :symbols(symbols-of($prop))));
        }
    }

    #| Array lemmas (M9, foundation 0.6.0): properties of `@a[i] = v`
    #| (List.E.store) and `@a.pop` (List.E.init), proved by structural
    #| induction on the list (the other variables generalized in the
    #| hypothesis), like the hash lemmas, when a goal uses them.
    has %!array-lemmas-ready;
    method !ensure-array-lemmas(Set $syms) {
        for Laws::Semantics::ELEMENT-TYPES -> $e {
            next if %!array-lemmas-ready{$e.name};
            next unless $syms.keys.first({ $_ eq list-op('store', $e) | list-op('pop', $e) | "List.{$e.name}.store" | "List.{$e.name}.init" });
            %!array-lemmas-ready{$e.name} = True;
            self!prove-array-lemmas($e);
        }
    }
    method !prove-array-lemmas($e) {
        my ($Bt, $It) = Laws::IR::BoolT, Laws::IR::IntT;
        my $L = ListT($e);
        my sub lv($n) { Laws::IR::Var.new(:name($n), :type($L)) }
        my sub iv($n) { Laws::IR::Var.new(:name($n), :type($It)) }
        my sub vv($n) { Laws::IR::Var.new(:name($n), :type($e)) }
        my sub op($b, $t, *@a) { ir-prim(list-op($b, $e), $t, |@a) }
        my sub elems($l) { op('elems', $It, $l) }
        my sub store($l, $i, $v) { op('store', $L, $l, $i, $v) }
        my sub at($l, $i) { op('at', $e, $l, $i) }
        my sub eq($a, $b) { p-holds(ir-eq($a, $b)) }
        my sub le($a, $b) { p-holds(ir-prim('int.le', $Bt, $a, $b)) }
        my sub lt($a, $b) { p-holds(ir-prim('int.lt', $Bt, $a, $b)) }
        my ($xs, $i, $j, $v) = lv('xs'), iv('i'), iv('j'), vv('v');
        my $zero = ir-int(0);
        my @lemmas =
            ('elems-nonnegative', (), (), le($zero, elems($xs))),
            ('store-elems', ($i, $v), (le($zero, $i), lt($i, elems($xs))), eq(elems(store($xs, $i, $v)), elems($xs))),
            ('store-elems-end', ($v,), (), eq(elems(store($xs, elems($xs), $v)), ir-prim('int.add', $It, elems($xs), ir-int(1)))),
            ('store-at', ($i, $v), (le($zero, $i), le($i, elems($xs))), eq(at(store($xs, $i, $v), $i), $v)),
            ('store-at-other', ($i, $j, $v), (le($zero, $i), le($i, elems($xs)), le($zero, $j), lt($j, elems($xs)), p-not(eq($i, $j))),
                eq(at(store($xs, $i, $v), $j), at($xs, $j))),
            ('init-elems', (), (le(ir-int(1), elems($xs)),), eq(elems(op('pop', $L, $xs)), ir-prim('int.sub', $It, elems($xs), ir-int(1)))),
            ('init-push', ($v,), (), eq(op('pop', $L, op('append', $L, $xs, op('cons', $L, $v, op('nil', $L)))), $xs));
        my $nonneg = False;     # elems >= 0 proved: its instance for the tail is a hypothesis of later steps
        for @lemmas -> ($name, @others, @pre, $concl) {
            my $id = "foundation::array-$name:{$e.name}";
            my $body = p-implies(p-and(|@pre), $concl);
            my ($h, $t) = vv('h0'), lv('t');
            my $cons = op('cons', $L, $h, $t);
            my $nil = op('nil', $L);
            my $ih = substitute($body, %(xs => $t));
            my $ih-all = @others ?? Laws::IR::ForAll.new(:vars(@others), :body($ih)) !! $ih;
            my $base = Goal.new(:id("$id#base"), :kind<foundation>, :vars(@others), :hyps(@pre.map({ substitute($_, %(xs => $nil)) })),
                :goal(substitute($concl, %(xs => $nil))), :description("$name: base case"));
            my $step = Goal.new(:id("$id#step"), :kind<foundation>, :vars(|@others, $h, $t),
                :hyps(|@pre.map({ substitute($_, %(xs => $cons)) }), $ih-all, |($nonneg ?? (le($zero, elems($t)),) !! ())),
                :goal(substitute($concl, %(xs => $cons))), :description("$name: step case"));
            my $ob = self.discharge($base);
            note "[laws-trace] array lemma $name:{$e.name} base {$ob.status}" if %*ENV<LAWS_TRACE>;
            next unless $ob.status eq 'PROVEN';
            my $os = self.discharge($step);
            note "[laws-trace] array lemma $name:{$e.name} step {$os.status}" if %*ENV<LAWS_TRACE>;
            next unless $os.status eq 'PROVEN';
            %!foundation-outcomes{$id} = [$ob, $os];
            $nonneg = True if $name eq 'elems-nonnegative';
            my $prop = Laws::IR::ForAll.new(:vars($xs, |@others), :body($body));
            @!hash-facts.push(Fact.new(:identity($id), :$prop, :symbols(symbols-of($prop))));
        }
    }

    #| Relevant facts: established theorems sharing definition symbols with the goal.
    method select-facts(Goal $g --> List) {
        return () unless $g.auto-facts;
        my $syms = set (|$g.hyps, $g.goal).map({ symbols-of($_).keys }).flat;
        return () unless $syms;
        $syms ∪= set $syms.keys.map({ |(%Laws::Semantics::OP-DEPENDS{$_} // ()) });
        # relevant: every symbol of the fact occurs in the goal or in the
        # definitions it reaches (a wrapper like rev = .reverse reaches the
        # primitive the library's laws are about)
        my $all = $syms ∪ set(self!reachable($syms));
        (|@!library, |@!hash-facts).grep({ .symbols && .symbols ⊆ $all })
            .sort({ -(.symbols ∩ $syms).elems, -(.symbols ∩ $all).elems, .identity })
            .head($!limits.max-theorems).List
    }
    method !reachable(Set $syms) {
        my %r; my @q = $syms.keys;
        my %prims;
        while @q {
            my $s = @q.shift; next if %r{$s}++;
            with %!defs{$s} {
                @q.append: .callees;
                for symbols-of(.body).keys -> $p { %prims{$p} = True; %prims{$_} = True for |(%Laws::Semantics::OP-DEPENDS{$p} // ()) }
            }
        }
        (|%r.keys, |%prims.keys)
    }

    #| Discharge one goal with the solver.  When facts would be selected
    #| automatically, the goal is first tried without them: quantified
    #| facts (non-linear ones in particular) can make an otherwise easy
    #| query time out.  If that attempt does not prove the goal, it is
    #| tried again with the selected facts.  A fact is a proved theorem, so
    #| adding facts never turns a true goal false; it can only help.
    #| &confirm, when given, tells whether a REFUTED outcome's model is a
    #| genuine counterexample (the verifier evaluates the law exactly at
    #| it).  A confirmed model ends the search: no set of facts can prove
    #| a law that is false at concrete values.  It only saves time: the
    #| caller confirms the outcome it gets back in any case.
    method discharge(Goal $g, :&confirm --> Outcome) {
        with %!hints{$g.id} -> $q {
            with self!replay($g, $q) { $!replayed++; return $_ }
        }
        my $o = self!discharge($g, :&confirm);
        # a model refuting the goal under the weaker hypotheses refutes
        # nothing about the law (it may violate the stronger ones), so a
        # REFUTED answer is not final when stronger hypotheses exist
        return $o if $o.status eq 'PROVEN' || !$g.strong-hyps || $g.satisfiability;
        # stronger (still valid) hypotheses, e.g. a generalized induction
        # hypothesis: they can help, but also distract the solver
        return $o if $o.status eq 'REFUTED' && &confirm && confirm($o);
        my $s = self!discharge($g.clone(:hyps(|$g.hyps, |$g.strong-hyps), :strong-hyps(())), :&confirm);
        $s.status eq 'PROVEN' ?? $s !! $o
    }
    method !discharge(Goal $g, :&confirm --> Outcome) {
        unless $g.kind eq 'foundation' {
            my $gs = set (|$g.hyps, $g.goal).map({ |symbols-of($_).keys });
            { my $rs = $gs ∪ set(self!reachable($gs)); self!ensure-hash-lemmas($rs); self!ensure-array-lemmas($rs) }
        }
        my @auto = (|$g.extra-auto, |self.select-facts($g)).unique(:as(*.identity)).grep({ $_.identity ∉ $g.facts.map(*.identity).Set });
        my $gsyms = set (|$g.hyps, $g.goal).map({ symbols-of($_).keys }).flat;
        my $found = $g.kind ne 'foundation' && !$g.satisfiability
            && so ($gsyms ∪ set(self!reachable($gsyms))).keys.first(*.starts-with('list.'));
        return self!attempt($g, :auto(@auto)) unless (@auto || $found) && !$g.satisfiability;
        # the attempt without facts (quantified facts make countermodels
        # unobtainable: the solver answers unknown) gets a short budget:
        # when it would succeed it usually does so quickly, and the
        # attempt with facts keeps the full time limit
        my $full = $g.timeout // $!limits.timeout;
        my $short = $full min 2;
        my $fnd = $found ?? 'ground' !! 'none';
        my $plain = self!attempt($g.clone(:timeout($short)), :auto(()), :foundation<none>);
        return $plain if $plain.status eq 'PROVEN';
        # a model of the weaker query (no facts) may be spurious; when the
        # law is false at it, no tier below can prove it
        return $plain if $plain.status eq 'REFUTED' && &confirm && confirm($plain);
        # Theorem selection is tried in tiers, cheap ones first.  Some
        # combinations of individually harmless facts make the solver loop
        # (reverse-append with append-assoc keeps creating new append and
        # reverse terms), so besides the full selection, each selected fact
        # alone and all-but-one are tried.  Every set is a subset of proved
        # theorems: soundness is the same as with the full set, only the
        # search changes.
        my @sets = @auto > 1 && !$g.exploratory ?? @auto.map({ [$_] }).List !! ();
        my @drop = !$g.exploratory && 2 < @auto <= 8 ?? (^@auto).map(-> $i { [@auto[(^@auto).grep(* != $i)]] }).List !! ();
        my sub subset-tier(@tier) {
            for @tier -> @sub {
                my $o = self!attempt($g.clone(:timeout($short)), :auto(@sub), :foundation($fnd));
                return $o.clone(:strategies(|$o.strategies, 'select-subset')) if $o.status eq 'PROVEN';
            }
            Nil
        }
        # e-graph: for an equation, saturate with the equational facts and
        # give the solver only the ground instances that joined the sides
        with self!egraph-attempt($g, @auto, $short) { return $_ }
        if $full > $short && !$g.exploratory {
            my $quick = self!attempt($g.clone(:timeout($short)), :auto(@auto), :foundation($fnd));
            return $quick if $quick.status eq 'PROVEN' | 'REFUTED';
        }
        with subset-tier(@sets) { return $_ }
        my $with = self!attempt($g, :auto(@auto), :foundation($fnd));
        return $with if $with.status eq 'PROVEN' | 'REFUTED';
        if $found && !$g.exploratory {
            # ground instances were not enough: the quantified foundation
            # lemmas also cover terms the solver creates while unfolding
            my $q = self!attempt($g, :auto(@auto), :foundation<quantified>);
            return $q if $q.status eq 'PROVEN' | 'REFUTED';
        }
        with subset-tier(@drop) { return $_ }
        # neither proved it: report the more informative outcome
        $plain.status eq 'REFUTED' ?? $plain !! $with
    }

    method !relevant-foundation(Goal $g, @hyps, $goal --> List) {
        # Satisfiability (vacuity, witnesses) needs a model, and quantified
        # facts make the solver answer unknown.  They are not needed there:
        # every model of the exact recursive definitions satisfies them.
        return () if $g.kind eq 'foundation' || $g.satisfiability;
        my $syms = set (|@hyps, $goal).map({ symbols-of($_).keys }).flat;
        $syms ∪= set self!reachable($syms);
        return () unless $syms.keys.first(*.starts-with('list.'));
        self.foundation-facts.grep({ .symbols ⊆ $syms }).List
    }

    method !egraph-attempt(Goal $g, @auto, Real $timeout) {
        my $goal = normalize(inline($g.goal, %!defs));
        note "[laws-trace] egraph: goal is not an equation: {$goal.Str.substr(0, 120)}" if %*ENV<LAWS_TRACE> && !($goal ~~ Laws::IR::Holds && $goal.expr ~~ Laws::IR::Prim && is-equality-op($goal.expr.op));
        return Nil unless $goal ~~ Laws::IR::Holds && $goal.expr ~~ Laws::IR::Prim && is-equality-op($goal.expr.op) && $goal.expr.args == 2;
        my @facts = (|$g.facts, |@auto).unique(:as(*.identity));
        my @rules = @facts.map({ |rules-of(.identity, normalize(inline(.prop, %!defs))) });
        note "[laws-trace] egraph: no equational facts among {@facts.map({ normalize(inline(.prop, %!defs)).Str.substr(0, 100) }).join(' | ')}" if %*ENV<LAWS_TRACE> && !@rules;
        return Nil unless @rules;
        my @hyps = $g.hyps.map({ normalize(inline($_, %!defs)) });
        my %inst = saturate($goal.expr.args[0], $goal.expr.args[1], @rules, :@hyps) // do {
            note "[laws-trace] egraph: {@rules.elems} rules, not joined: {$goal.Str.substr(0, 120)}" if %*ENV<LAWS_TRACE>;
            return Nil
        };
        note "[laws-trace] egraph: joined with {%inst.values.map(*.elems).sum} instances of {%inst.keys.sort.join(', ')}" if %*ENV<LAWS_TRACE>;
        my %sym = @facts.map({ .identity => .symbols }).Hash;
        my @ground = %inst.sort(*.key).map({ Fact.new(:identity(.key), :prop(p-and(|.value)), :symbols(%sym{.key} // set())) });
        my $o = self!attempt($g.clone(:facts(@ground), :timeout($timeout), :!auto-facts), :auto(()), :foundation<none>);
        $o.status eq 'PROVEN' ?? $o.clone(:strategies(|$o.strategies, 'egraph')) !! Nil
    }

    #| Rebuild the hinted query for $g under the hint's facts, for each way
    #| the search could have posed it, and solve it only if the text is
    #| identical (see %.hints).  Nil when no rebuilt query matches or the
    #| solver does not prove it.
    method !replay(Goal $g, Str $q) {
        return Nil if $g.satisfiability;
        unless $g.kind eq 'foundation' {
            my $gs = set (|$g.hyps, $g.goal).map({ |symbols-of($_).keys });
            { my $rs = $gs ∪ set(self!reachable($gs)); self!ensure-hash-lemmas($rs); self!ensure-array-lemmas($rs) }
        }
        my @ids = $q.lines.grep(*.starts-with('; fact ')).map(*.substr(7).trim).unique;
        my %pool = (|$g.extra-auto, |@!library, |@!hash-facts).map({ .identity => $_ });
        my @auto = @ids.map({ %pool{$_} }).grep(*.defined);
        my @goals = $g, |($g.clone(:hyps(|$g.hyps, |$g.strong-hyps), :strong-hyps(())) if $g.strong-hyps);
        for @goals -> $gv {
            for <quantified none ground> -> $f {
                for (@auto.List, ()) -> @a {
                    my $dry = self!attempt($gv, :auto(@a), :foundation($f), :dry);
                    next unless $dry.status eq 'DRY' && $dry.smt eq $q;
                    my $o = self!attempt($gv, :auto(@a), :foundation($f));
                    note "[laws-trace] replayed {$g.id}: {$o.status}" if %*ENV<LAWS_TRACE>;
                    return $o.status eq 'PROVEN' ?? $o !! Nil;
                }
            }
        }
        note "[laws-trace] hint for {$g.id} does not match a query of this engine" if %*ENV<LAWS_TRACE>;
        Nil
    }

    method !attempt(Goal $g, :@auto, Str :$foundation = 'quantified', Bool :$dry = False --> Outcome) {
        my $t0 = now;
        my @strategies = 'normalize', 'inline';
        my sub out($status, *%o) {
            note sprintf("[laws-trace] %-16s %-10s %6.2fs facts=%d x=%s t=%s %s", $g.kind, $status, now - $t0, @auto.elems, $g.exploratory, $g.timeout // "-", $g.description.substr(0, 60))
                if %*ENV<LAWS_TRACE>;
            Outcome.new(:$status, :goal($g), :time(now - $t0), :strategies(@strategies), |%o)
        }
        if !$dry && ++$!solver-calls > $!limits.max-solver-calls {
            return out('TIMEOUT', :detail("solver call limit ({$!limits.max-solver-calls}) reached"));
        }
        # 1. normalize and inline non-recursive definitions
        my @hyps = $g.hyps.map({ normalize(inline($_, %!defs)) });
        my $goal = normalize(inline($g.goal, %!defs));
        if !$g.satisfiability && ($goal ~~ Laws::IR::PTrue) {
            return out('PROVEN', :detail('closed by normalization'));
        }
        # 2. facts: explicit + automatically selected
        my @facts = (|$g.facts, |@auto).unique(:as(*.identity));
        @strategies.push('select') if @facts > $g.facts;
        # 3. unfold recursive definitions (ground instances, bounded)
        my @instances;
        my %done;
        my @frontier = (|@hyps, $goal).map({ |recursive-calls($_, %!defs) });
        my $rounds = $!limits.unfold-depth + ([max] 0, |$g.extra-unfold.values);
        for ^$rounds {
            my @next;
            for @frontier -> $c {
                next if %done{$c.Str}++;
                last if @instances >= $!limits.max-unfold-terms;
                my $inst = unfolding-instance($c, %!defs);
                @instances.push($inst);
                @next.append: recursive-calls($inst, %!defs);
            }
            @frontier = @next;
            last unless @frontier;
        }
        @strategies.push('unfold') if @instances;
        my @found = $foundation ne 'none' ?? self!relevant-foundation($g, (|@hyps, |@instances), $goal) !! ();
        @facts = (|@facts, |@found).unique(:as(*.identity)) if $foundation eq 'quantified';
        @strategies.push('select') if @facts > $g.facts && 'select' ∉ @strategies;
        # 3b. ground instances of the (proven) foundation lemmas for the
        # elems terms of this query: a solver handles these far better than
        # the quantified lemma
        if $foundation eq 'ground' && @found {
            my $bound0 = set $g.vars.map(*.name);
            my %terms;
            for (|@hyps, $goal, |@instances) -> $n {
                walk($n, -> $x {
                    if $x ~~ Laws::IR::Prim && $x.op.starts-with('list.elems:') && free-vars($x).keys.all ∈ $bound0 {
                        %terms{$x.Str} //= $x;
                    }
                });
            }
            for @found -> $f {
                my $en = $f.identity.split(':')[*-1];
                my @inst = %terms.values.grep(*.op eq "list.elems:$en").sort(*.Str)
                    .map({ p-holds(ir-prim('int.ge', Laws::IR::BoolT, $_, ir-int(0))) });
                @facts.push: Fact.new(:identity($f.identity), :prop(p-and(|@inst)), :symbols($f.symbols)) if @inst;
            }
        }
        # 4. lower and check
        my $low = Laws::Lower::Lowering.new(:defs(%!defs));
        my ($smt-hyps, $smt-goal, @smt-facts, @smt-inst);
        try {
            CATCH { default { return out('ERROR', :detail("lowering failed: {.message}")) } }
            $smt-hyps = @hyps.map({ $low.prop($_) }).eager.List;
            $smt-goal = $low.prop($goal);
            @smt-facts = @facts.map({ $_ => $low.prop(normalize(inline(.prop, %!defs))) }).eager;
            @smt-inst = @instances.map({ $low.prop($_) }).eager;
        }
        my @vars = $g.vars.unique(:as(*.name));
        my $bound = set @vars.map(*.name);
        for (|@hyps, $goal, |@instances).map({ free-vars($_).keys }).flat.unique -> $n {
            return out('ERROR', :detail("internal: free variable \$$n is not bound in goal {$g.id}")) unless $n ∈ $bound;
        }
        # a dry attempt builds the query text only (replay, see %.hints)
        my $s = $dry ?? DrySolver.new !! self!solver;
        my @script;
        my $status; my %model; my @used; my $detail = '';
        $!lock.protect: {
            # every query starts from a fresh solver state (deterministic
            # outcomes, independent of earlier queries)
            $s.reset(:produce-unsat-cores, :produce-models);
            $s.scope: {
                my @all-terms = (|$smt-hyps.list, $smt-goal, |@smt-facts.map(*.value), |@smt-inst);
                for $low.datatypes(@all-terms, :sorts(@vars.map({ sort-of(.type) }))) -> $c {
                    $s.command($c); @script.push: $c.Str;
                }
                my @recdefs = $low.recursive-definitions(@all-terms);
                for $low.functions.values.sort(*.name) -> $f {
                    $s.command(SMT::LIB::DeclareFun.new(:sig($f))); @script.push: SMT::LIB::DeclareFun.new(:sig($f)).Str;
                }
                for @recdefs -> $c { $s.command($c); @script.push: $c.Str }
                for @vars -> $v {
                    $s.declare(smt-var-name($v.name), sort-of($v.type)); @script.push: "(declare-const {smt-var-name($v.name)} {sort-of($v.type).Str})";
                }
                my $i = 0;
                for @smt-facts -> $p {
                    my $label = 'fact!' ~ $i++;
                    $s.command(SMT::LIB::Assert.new(:term($p.value), :$label)); @script.push: "; fact {$p.key.identity}\n" ~ SMT::LIB::Assert.new(:term($p.value), :$label).Str;
                }
                my %labels = (^@smt-facts).map({ 'fact!' ~ $_ => @smt-facts[$_].key.identity });
                for @smt-inst -> $t { $s.assert($t); @script.push: "; unfolding\n" ~ SMT::LIB::Assert.new(:term($t)).Str }
                for $smt-hyps.list -> $t { $s.assert($t); @script.push: SMT::LIB::Assert.new(:term($t)).Str }
                unless $g.satisfiability {
                    my $neg = smt-app('not', $smt-goal);
                    $s.assert($neg); @script.push: SMT::LIB::Assert.new(:term($neg)).Str;
                }
                @script.push: '(check-sat)';
                return out('DRY', :smt(@script.join("\n"))) if $dry;
                $status = $s.check(:timeout($g.timeout // $!limits.timeout));
                $detail = $s.last-check.reason;
                if $status ~~ SMT::Backend::SAT {
                    for @vars -> $v {
                        my $r = try $s.values(SMT::LIB::Var.new(:name(smt-var-name($v.name)), :sort(sort-of($v.type))));
                        with $r { if .[0].value ~~ SMT::LIB::Term { my $dv = $low.decode(.[0].value, $v.type); %model{$v.name} = $dv if $dv.defined } }
                    }
                }
                if $status ~~ SMT::Backend::UNSAT && @smt-facts {
                    my $core = try $s.command(SMT::LIB::GetUnsatCore.new, :timeout(10));
                    with $core {
                        my $n = .response.payload;
                        @used = $n.items.map(*.name).grep({ %labels{$_}:exists }).map({ %labels{$_} }) if $n ~~ SExpression::List;
                    }
                }
            }
        }
        my $smt = $!keep-smt ?? @script.join("\n") !! '';
        @strategies.push('smt');
        if $g.satisfiability {
            return out($status ~~ SMT::Backend::SAT ?? 'SATISFIABLE' !! $status ~~ SMT::Backend::UNSAT ?? 'UNSATISFIABLE'
                       !! status-name($status), :%model, :$detail, :$smt);
        }
        given $status {
            when SMT::Backend::UNSAT { out('PROVEN', :used-facts(@used), :$smt) }
            when SMT::Backend::SAT   { out('REFUTED', :%model, :detail('solver model for the negated goal'), :$smt,
                                           :used-facts(@facts.map(*.identity))) }
            default { out(status-name($status), :$detail, :$smt) }
        }
    }
}

sub status-name($s --> Str) {
    given $s {
        when SMT::Backend::TIMEOUT   { 'TIMEOUT' }
        when SMT::Backend::CANCELLED { 'CANCELLED' }
        when SMT::Backend::UNKNOWN   { 'UNKNOWN' }
        when SMT::Backend::UNSUPPORTED { 'UNSUPPORTED' }
        default { 'ERROR' }
    }
}
