#| Export of laws to Lean 4 (Milestone 9: Lean backend feasibility).
#|
#| Translates a law, and every definition it depends on, into a Lean 4
#| file, then (optionally) has Lean check it:
#|
#|   * each definition becomes a Lean `def`.  Its parameter premises become
#|     explicit proof arguments, and every call site must prove them
#|     (`by omega`).  A recursive definition gets `termination_by` the
#|     measure the verifier found, and Lean checks the decrease itself.
#|   * an operation that fails in Raku outside its domain (div, mod, %%,
#|     [i], [k..*], reduce) takes a proof that it is inside it, so Lean
#|     checks failure-freedom; a return constraint (--> UInt:D) becomes
#|     `<def>.returns`, a conjunct of the statement;
#|   * the law becomes `def <law>.statement : Prop` (no proof needed);
#|   * a `theorem` is added only when Lean's own automation proves the
#|     statement.  The exporter never writes `sorry`, `admit` or `axiom`,
#|     and a proved theorem is accepted only if `#print axioms` lists
#|     nothing beyond Lean's three standard axioms.
#|
#| Lean is *outside* the trusted verification path: an exported or
#| Lean-proved law is not PROVEN because of it, and a Lean result never
#| changes a law's status.  The fragment is Int, Bool and finite lists of
#| them; anything else raises LeanUnsupported with the reason.  The
#| semantic mapping (notably Raku's floor `div`/`mod` as Int.fdiv/Int.fmod,
#| not Lean's Euclidean `/` and `%`) is differentially tested against Raku
#| in t/laws/9a-lean.rakutest.
use Laws::IR;
unit module Laws::Lean;
my constant Type = Laws::IR::Type;
my constant Expr = Laws::IR::Expr;
my constant Const = Laws::IR::Const;
my constant Var = Laws::IR::Var;
my constant If = Laws::IR::If;
my constant Let = Laws::IR::Let;
my constant Call = Laws::IR::Call;
my constant Prim = Laws::IR::Prim;
my constant Lambda = Laws::IR::Lambda;
my constant Prop = Laws::IR::Prop;
my constant PTrue = Laws::IR::PTrue;
my constant PFalse = Laws::IR::PFalse;
my constant Holds = Laws::IR::Holds;
my constant And = Laws::IR::And;
my constant Or = Laws::IR::Or;
my constant Not = Laws::IR::Not;
my constant Implies = Laws::IR::Implies;
my constant ForAll = Laws::IR::ForAll;
my constant Exists = Laws::IR::Exists;
my constant FunctionDef = Laws::IR::FunctionDef;
my constant Theorem = Laws::IR::Theorem;

class LeanUnsupported is Exception is export {
    has Str $.detail is required;
    method message() { "not exportable to Lean: $!detail" }
}
sub nope(Str $d) { die LeanUnsupported.new(:detail($d)) }

#| A Lean identifier for a Raku name (escaped with « »).  Names are
#| checked so that no text can escape the quotes.
our sub lean-name(Str $n --> Str) is export {
    nope("name '$n' has characters outside [A-Za-z0-9_'-:%]")
        unless $n ~~ /^ <[A..Z a..z 0..9 _ \' \- : %]>+ $/;
    "«$n»"
}

our sub lean-type(Type $t --> Str) is export {
    given $t.name {
        when 'Int'  { 'Int' }
        when 'Bool' { 'Bool' }
        when 'List' | 'Seq' | 'Array' {
            my $e = $t.params[0];
            nope("lists of $e (only lists of Int and Bool are exported)") unless $e.name eq 'Int' | 'Bool';
            "(List {$e.name})"
        }
        default { nope("type $t (only Int, Bool and lists of them are exported)") }
    }
}

# the tactic proving a premise of a called definition
constant PREMISE-TACTIC = '(by first | omega | (simp_all <;> omega) | simp_all | decide)';
# the tactic proving the decrease of a recursive call
constant DECREASE-TACTIC = 'all_goals (simp_wf; first | omega | (simp only [Prod.lex_def]; omega) | (simp_all [Prod.lex_def, List.length_drop, List.length_cons, List.length_append, List.length_reverse]; omega) | decreasing_tactic)';
#| Every exported file starts with this (named hypotheses are often unused).
#| The operations that fail in Raku outside their domain take a proof that
#| they are inside it, so that Lean checks they cannot fail (as Laws'
#| safety obligations do).
our $PRELUDE = q:to/LEAN/;
set_option linter.unusedVariables false

-- Raku's div and mod are floor division: the remainder has the divisor's sign
abbrev Laws.div (a b : Int) (_ : b ≠ 0) : Int := Int.fdiv a b
abbrev Laws.mod (a b : Int) (_ : b ≠ 0) : Int := Int.fmod a b
abbrev Laws.divisible (a b : Int) (_ : b ≠ 0) : Prop := a % b = 0
abbrev Laws.at {α : Type} [Inhabited α] (xs : List α) (i : Int) (_ : 0 ≤ i ∧ i < xs.length) : α := xs[i.toNat]!
abbrev Laws.drop {α : Type} (xs : List α) (k : Int) (_ : 0 ≤ k) : List α := xs.drop k.toNat
abbrev Laws.reduce {α : Type} [Inhabited α] (f : α → α → α) (xs : List α) (_ : xs.length ≥ 2) : α := xs.tail.foldl f xs.head!

LEAN
#| Lemmas the automation unfolds and rewrites with (floor division as
#| Euclidean division plus a correction, which omega understands).
our @SIMP = <Laws.div Laws.mod Laws.divisible Laws.at Laws.drop Laws.reduce Int.fdiv_eq_ediv Int.fmod_eq_emod>;
#| The only axioms a Lean-proved theorem may depend on.
our @STANDARD-AXIOMS = <propext Classical.choice Quot.sound>;

class Exporter is export {
    has %.defs;            #= identity => Laws::IR::FunctionDef
    has &.measure;         #= (identity --> Str|Nil): the termination measure of a recursive definition
    has Int $!h = 0;

    method !hyp(--> Str) { 'h_' ~ ++$!h }

    #| A Bool-typed IR expression as a Lean proposition.
    method prop-of(Expr $e --> Str) {
        if $e ~~ Const { return $e.value ?? 'True' !! 'False' }
        if $e ~~ Prim {
            my @a = $e.args;
            given $e.op {
                when 'int.eq' { return "({self.term(@a[0])} = {self.term(@a[1])})" }
                when 'int.ne' { return "({self.term(@a[0])} ≠ {self.term(@a[1])})" }
                when 'int.lt' { return "({self.term(@a[0])} < {self.term(@a[1])})" }
                when 'int.le' { return "({self.term(@a[0])} ≤ {self.term(@a[1])})" }
                when 'int.gt' { return "({self.term(@a[0])} > {self.term(@a[1])})" }
                when 'int.ge' { return "({self.term(@a[0])} ≥ {self.term(@a[1])})" }
                # a %% b is (a mod b == 0); for b != 0 (its precondition) that
                # is b | a, i.e. the Euclidean remainder is 0
                when 'int.divisible' { return "(Laws.divisible {self.term(@a[0])} {self.term(@a[1])} {PREMISE-TACTIC})" }
                when 'bool.not' { return "(¬ {self.prop-of(@a[0])})" }
                when 'bool.and' { return "({self.prop-of(@a[0])} ∧ {self.prop-of(@a[1])})" }
                when 'bool.or'  { return "({self.prop-of(@a[0])} ∨ {self.prop-of(@a[1])})" }
                when 'bool.eq'  { return "({self.term(@a[0])} = {self.term(@a[1])})" }
                when .starts-with('list.eq:') { return "({self.term(@a[0])} = {self.term(@a[1])})" }
                default { }
            }
        }
        "({self.term($e)} = true)"
    }

    #| An IR expression as a Lean term.
    method term(Expr $e --> Str) {
        given $e {
            when Const {
                return $e.value ?? 'true' !! 'false' if $e.value ~~ Bool;
                nope("constant of type {$e.type}") unless $e.value ~~ Int;
                return "({$e.value} : Int)";
            }
            when Var { lean-type($e.type); return lean-name($e.name) }
            when If {
                lean-type($e.type);
                return "(if {self!hyp} : {self.prop-of($e.cond)} then {self.term($e.then)} else {self.term($e.else)})";
            }
            when Let {
                # pure: substituting keeps the value, and lets omega see it
                return self.term(substitute($e.body, %($e.var.name => $e.value)));
            }
            when Call {
                my $d = %!defs{$e.fn} // nope("definition {$e.fn} is not available");
                nope("{$e.fn} is not a function definition") unless $d ~~ FunctionDef;
                my @args = $e.args.map({ self.term($_) });
                my $n = $d.params.map(*.premises.elems).sum;
                return "({lean-name($e.fn)} {(|@args, |(PREMISE-TACTIC xx $n)).join(' ')})";
            }
            when Prim { return self!prim($e) }
            default { nope("expression {$e.^name}") }
        }
    }

    method !lambda(Expr $f --> Str) {
        nope('a higher-order argument that is not a lambda') unless $f ~~ Lambda;
        "(fun {$f.params.map({ "({lean-name(.name)} : {lean-type(.type)})" }).join(' ')} => {self.term($f.body)})"
    }

    method !prim(Prim $e --> Str) {
        my @a = $e.args;
        my &t = -> $x { self.term($x) };
        my $op = $e.op;
        return "(decide {self.prop-of($e)})" if $e.type.name eq 'Bool' && $op ne any(<list.at:Bool list.reduce:Bool>) && !$op.starts-with('list.fold:');
        given $op {
            when 'int.add' { "({t(@a[0])} + {t(@a[1])})" }
            when 'int.sub' { "({t(@a[0])} - {t(@a[1])})" }
            when 'int.mul' { "({t(@a[0])} * {t(@a[1])})" }
            when 'int.neg' { "(- {t(@a[0])})" }
            when 'int.abs' { my $x = t(@a[0]); "(if $x < 0 then - $x else $x)" }
            # Raku div/mod are floor division (the remainder has the
            # divisor's sign): Int.fdiv/Int.fmod, not Lean's / and %
            when 'int.div' { "(Laws.div {t(@a[0])} {t(@a[1])} {PREMISE-TACTIC})" }
            when 'int.mod' { "(Laws.mod {t(@a[0])} {t(@a[1])} {PREMISE-TACTIC})" }
            when 'int.max' { "(max {t(@a[0])} {t(@a[1])})" }
            when 'int.min' { "(min {t(@a[0])} {t(@a[1])})" }
            when 'list.sum:Int' { "(List.foldr (fun (x y : Int) => x + y) 0 {t(@a[0])})" }
            when 'list.product:Int' { "(List.foldr (fun (x y : Int) => x * y) 1 {t(@a[0])})" }
            default {
                my ($base, @types) = $op.split(':');
                nope("primitive $op") unless $base.starts-with('list.');
                lean-type(ListT($_)) for @types.map({ Type.new(:name($_)) });
                given $base {
                    when 'list.nil'    { "([] : List {@types[0]})" }
                    when 'list.cons'   { "({t(@a[0])} :: {t(@a[1])})" }
                    when 'list.elems'  { "(({t(@a[0])}).length : Int)" }
                    when 'list.append' { "({t(@a[0])} ++ {t(@a[1])})" }
                    when 'list.reverse' { "(List.reverse {t(@a[0])})" }
                    when 'list.seq-list' | 'list.array-list' { t(@a[0]) }
                    # with a proof of its precondition (0 <= i < elems)
                    when 'list.at'     { "(Laws.at {t(@a[0])} {t(@a[1])} {PREMISE-TACTIC})" }
                    # with a proof of k >= 0
                    when 'list.drop'   { "(Laws.drop {t(@a[0])} {t(@a[1])} {PREMISE-TACTIC})" }
                    when 'list.map'    { "(List.map {self!lambda(@a[0])} {t(@a[1])})" }
                    when 'list.grep'   { "(List.filter {self!lambda(@a[0])} {t(@a[1])})" }
                    # fold(body(acc, x), list, init): the elements in order
                    when 'list.fold'   { "(List.foldl {self!lambda(@a[0])} {t(@a[2])} {t(@a[1])})" }
                    # at least two elements by its precondition: a left fold from the first
                    when 'list.reduce' { "(Laws.reduce {self!lambda(@a[0])} {t(@a[1])} {PREMISE-TACTIC})" }
                    default { nope("primitive $op") }
                }
            }
        }
    }

    #| An IR proposition as a Lean proposition.  Hypotheses are named, so
    #| that the proofs of call premises inside the conclusion can use them.
    method prop(Prop $p --> Str) {
        given $p {
            when PTrue  { 'True' }
            when PFalse { 'False' }
            when Holds  { self.prop-of($p.expr) }
            when And    { '(' ~ $p.props.map({ self.prop($_) }).join(' ∧ ') ~ ')' }
            when Or     { '(' ~ $p.props.map({ self.prop($_) }).join(' ∨ ') ~ ')' }
            when Not    { "(¬ {self.prop($p.prop)})" }
            when Implies { "(({self!hyp} : {self.prop($p.left)}) → {self.prop($p.right)})" }
            when ForAll { "(∀ {self!binders($p.vars)}, {self.prop($p.body)})" }
            when Exists { "(∃ {self!binders($p.vars)}, {self.prop($p.body)})" }
            default { nope("proposition {$p.^name}") }
        }
    }
    method !binders(@vars --> Str) { @vars.map({ "({lean-name(.name)} : {lean-type(.type)})" }).join(' ') }

    #| Definitions a node depends on, callees first.
    method dependencies($node --> List) {
        my @order; my %state;
        my sub visit(Str $id) {
            return if (%state{$id} // '') eq 'done';
            nope("definitions that call each other ($id)") if (%state{$id} // '') eq 'active';
            %state{$id} = 'active';
            my $d = %!defs{$id} // nope("definition $id is not available");
            nope("$id is not a function definition") unless $d ~~ FunctionDef;
            visit($_) for dependencies($d.body).keys.grep(* ne $id).sort;
            %state{$id} = 'done';
            @order.push: $d;
        }
        visit($_) for dependencies($node).keys.sort;
        @order.List
    }

    method definition(FunctionDef $d --> Str) {
        $!h = 0;
        my @bind = $d.params.map({ "({lean-name(.name)} : {lean-type(.type)})" });
        for $d.params -> $p { @bind.push: "({self!hyp} : {self.prop($_)})" for $p.premises }
        my $body = self.term($d.body);
        my $out = "def {lean-name($d.identity)} {@bind.join(' ')} : {lean-type($d.result)} :=\n  $body\n";
        if $d.recursive {
            my $m = &!measure ?? &!measure($d.identity) !! Nil;
            nope("no termination measure is known for {$d.identity}") without $m;
            my @m = $m.split(',').map(-> $n {
                my $p = $d.params.first(*.name eq $n) // nope("measure \$$n of {$d.identity}");
                $p.type.name eq 'Int' ?? "({lean-name($n)}).toNat" !! "({lean-name($n)}).length"
            });
            $out ~= "termination_by {@m == 1 ?? @m[0] !! '(' ~ @m.join(', ') ~ ')'}\ndecreasing_by {DECREASE-TACTIC}\n";
        }
        $out
    }

    #| The return constraint of a definition, as a Lean Prop: Raku dies
    #| when a routine returns a value violating it (`--> UInt:D`), so a law
    #| over the definition holds only if the constraint does.
    method returns(FunctionDef $d --> Str) {
        $!h = 0;
        my $call = Call.new(:fn($d.identity), :type($d.result), :args($d.params.map(*.var)));
        my $pre = $d.params.map(*.premises).flat;
        my $body = p-and(|$d.result-premises.map({ substitute($_, %(result => $call)) }));
        my $p = $pre ?? p-implies(p-and(|$pre), $body) !! $body;
        "def {lean-name($d.identity)}.returns : Prop :=\n  {self.prop($d.params ?? ForAll.new(:vars($d.params.map(*.var)), :body($p)) !! $p)}\n"
    }

    #| The statement of a theorem (a Lean Prop): the return constraints of
    #| the definitions it uses, and the law.
    method statement(Theorem $th, @deps --> Str) {
        $!h = 0;
        my $law = self.prop($th.proposition);
        my @parts = (|@deps.grep(*.result-premises).map({ lean-name(.identity) ~ '.returns' }), $law);
        "def {lean-name($th.identity) ~ '.statement'} : Prop :=\n  {@parts.join("\n  ∧ ")}\n"
    }

    #| The Lean proof attempt: automation only.
    method proof(Theorem $th, @deps --> Str) {
        my $simp = '[' ~ (|@deps.map({ lean-name(.identity) }), |@SIMP).join(', ') ~ ']';
        my $stmt = lean-name($th.identity) ~ '.statement';
        my @ret = @deps.grep(*.result-premises).map({ lean-name(.identity) ~ '.returns' });
        "theorem {lean-name($th.identity)} : $stmt := by\n"
        ~ "  unfold {($stmt, |@ret).join(' ')}\n"
        ~ (@ret ?? "  refine ⟨{('?_' xx @ret + 1).join(', ')}⟩\n" !! '')
        ~ "  all_goals first\n"
        ~ "  | (intros; omega)\n"
        ~ "  | (intros; simp_all; done)\n"
        ~ "  | (intros; simp_all $simp; done)\n"
        ~ "  | (intros; simp_all $simp <;> omega)\n"
        ~ "  | (intros; simp_all $simp <;> split <;> omega)\n"
        ~ self!induction($th, $simp)
        ~ "  | decide\n"
    }

    #| Structural induction on each list parameter (other parameters generalized).
    method !induction(Theorem $th, Str $simp --> Str) {
        my @v = $th.params.map(*.var);
        return '' unless @v && $th.proposition ~~ ForAll;
        my $intro = 'intro ' ~ @v.map({ lean-name(.name) }).join(' ');
        @v.grep(*.type.name eq 'List').map(-> $l {
            my @others = @v.grep(* !=== $l).map({ lean-name(.name) });
            my $gen = @others ?? " generalizing {@others.join(' ')}" !! '';
            "  | ($intro; induction {lean-name($l.name)}$gen <;> simp_all $simp <;> omega)\n"
            ~ "  | ($intro; induction {lean-name($l.name)}$gen <;> simp_all $simp; done)\n"
        }).join
    }

    #| The whole Lean file for a theorem.
    method file(Theorem $th, Bool :$proof = False --> Str) {
        my @deps = self.dependencies($th.proposition);
        my $out = "-- Generated by Laws (laws export-lean) from {$th.identity}.\n"
            ~ "-- Lean is not part of Laws' trusted verification path: nothing here changes a law's status.\n\n"
            ~ $PRELUDE;
        $out ~= self.definition($_) ~ "\n" for @deps;
        $out ~= self.returns($_) ~ "\n" for @deps.grep(*.result-premises);
        $out ~= self.statement($th, @deps);
        $out ~= "\n" ~ self.proof($th, @deps) ~ "\n#print axioms {lean-name($th.identity)}\n" if $proof;
        $out
    }
}

#| The lean executable, if one is installed.
our sub lean-executable(--> Str) is export {
    my @dirs = |(%*ENV<PATH> // '').split(':'), $*HOME.add('.elan/bin').Str;
    for @dirs -> $d { my $f = $d.IO.add('lean'); return $f.Str if $f.x }
    Nil
}

#| Run Lean on a source text.  Returns (exit code, output).
our sub run-lean(Str $source, Real :$timeout = 120 --> List) is export {
    my $lean = lean-executable() // return (-1, 'lean is not installed');
    my $dir = $*TMPDIR.add("laws-lean-{$*PID}-{now.Rat.Str.subst('.', '')}-{1_000_000_000.rand.Int}");
    $dir.mkdir;
    LEAVE { .unlink for $dir.dir; $dir.rmdir }
    my $file = $dir.add('Export.lean');
    $file.spurt($source);
    my $p = Proc::Async.new($lean, $file.Str);
    my $out = '';
    $p.stdout.tap({ $out ~= $_ });
    $p.stderr.tap({ $out ~= $_ });
    my $done = $p.start(:cwd($dir));
    my $code = await Promise.anyof($done, Promise.in($timeout)).then({
        if $done.status ~~ Kept { my $pr = $done.result; $pr.exitcode } else { $p.kill(SIGKILL); -2 }
    });
    my $ = try await $done;
    ($code, $out.subst($file.Str, 'Export.lean', :g))
}

#| The axioms `#print axioms` reports for a theorem in Lean's output.
#| A theorem with no axioms prints "does not depend on any axioms".
our sub printed-axioms(Str $output, Str $identity --> List) is export {
    my $line = $output.lines.first(*.contains("'{lean-name($identity)}'")) // return ('<no #print axioms output>',);
    return () if $line.contains('does not depend on any axioms');
    $line ~~ / 'depends on axioms:' \s* '[' (<-[\]]>*) ']' / or return ('<unparsed #print axioms output>',);
    (~$0).split(/','\s*/).map(*.trim).grep(*.chars).List
}

#| The result of exporting and checking one theorem with Lean.
class LeanResult is export {
    has Str $.identity is required;
    has Str $.status is required;     #= UNSUPPORTED | NO-LEAN | REJECTED | STATED | LEAN-PROVED
    has Str $.source = '';
    has Str $.detail = '';
}

#| Export a theorem and check it with Lean: the definitions and the
#| statement must elaborate (definitions terminate, call premises hold),
#| then Lean's automation is tried on the statement.
our sub check-with-lean(Exporter $x, Theorem $th, Real :$timeout = 120 --> LeanResult) is export {
    my $id = $th.identity;
    my $stated = try $x.file($th);
    without $stated {
        return LeanResult.new(:identity($id), :status<UNSUPPORTED>, :detail($!.message)) if $! ~~ LeanUnsupported;
        $!.rethrow;
    }
    return LeanResult.new(:identity($id), :status<NO-LEAN>, :source($stated), :detail('lean is not installed'))
        without lean-executable();
    my ($c1, $o1) = run-lean($stated, :$timeout);
    return LeanResult.new(:identity($id), :status<REJECTED>, :source($stated),
        :detail($c1 == -2 ?? 'Lean timed out' !! "Lean rejected the definitions or the statement:\n$o1")) if $c1 != 0 || $o1 ~~ /sorry/;
    my $proved = $x.file($th, :proof);
    my ($c2, $o2) = run-lean($proved, :$timeout);
    if $c2 == 0 {
        # the axioms the theorem depends on: only Lean's standard ones
        my @ax = printed-axioms($o2, $th.identity);
        my @bad = @ax.grep(* ∉ @STANDARD-AXIOMS);
        return LeanResult.new(:identity($id), :status<REJECTED>, :source($proved),
            :detail("the Lean proof depends on non-standard axioms: {@bad.join(', ') || 'sorry'}")) if @bad || $o2 ~~ /sorry/;
        return LeanResult.new(:identity($id), :status<LEAN-PROVED>, :source($proved),
            :detail('proved by Lean automation; axioms: ' ~ (@ax ?? @ax.join(', ') !! 'none')));
    }
    LeanResult.new(:identity($id), :status<STATED>, :source($stated),
        :detail('definitions and statement checked by Lean; Lean automation did not prove it'))
}
