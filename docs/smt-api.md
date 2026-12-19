# SMT library reference

The SMT library is independent of Laws. It can be used on its own to
build and solve SMT-LIB problems from Raku.

## Sessions

```raku
use SMT;

my $solver = SMT::Solver.new(:backend<z3>, :timeout(5));   # one persistent z3 process
say $solver.identity;                          # "z3 5.1.0"
say $solver.capabilities.supports('NIA');      # capability discovery

my $x = $solver.int('x');                       # declare-const x Int
my $y = $solver.int('y');
$solver.assert: $x + $y == 10;                  # operators build typed terms
$solver.assert: $x > $y;

if $solver.check ~~ SAT {                       # SAT UNSAT UNKNOWN TIMEOUT CANCELLED UNSUPPORTED ERROR PROCESS-FAILURE
    my $m = $solver.model;
    say $m.raku-value('x');
}

$solver.scope: {                                # push … pop, restored even on exceptions
    $solver.assert: $x < 0;
    say $solver.check;                          # UNSAT
};

$solver.close;
```

* `int`, `bool`, `real`, `declare(name, sort)`, `fun(name, @arg-sorts, result)`.
* `assert(term)`, `check(:timeout, :assuming)`, `model` (only after SAT;
  otherwise `NoModelError`), `values(@terms)`.
* `push`, `pop`, `depth`, `scope(&block)`.
* `eval(SMT::LIB::Script)` runs a script and returns the responses.
* `cancel` kills a running query (CANCELLED). `close` ends the session.
* Timeouts: the solver's soft timeout, then a hard deadline that kills
  the process. A timeout is always TIMEOUT, never SAT or UNSAT.
* A crashed or desynchronised process gives PROCESS-FAILURE or ERROR. Its
  stderr is captured (`$solver.stderr`), and the session is discarded.
* `SMT::Solver.new(:backend<cvc5>)` currently fails with UNSUPPORTED.

Terms never coerce to `Bool`: `if $x > 1 { }` throws
`BoolCoercionError`, so a symbolic comparison cannot silently become a
Raku truth value. The operators are lexically scoped to code that
`use SMT`. Ordinary arithmetic elsewhere is unaffected.

`use SMT::Connectives;` (before `use SMT;`) adds `¬ ∧ ∨ ⇒`.

## The `smt { … }` DSL

```raku
use SMT;
my Int $minimum = 10;
my $script = smt {
    (declare-const y Int)
    (assert (>= y {$minimum}))     ; Raku values are interpolated as typed terms
    (check-sat)
    (get-model)
};
my @responses = $solver.eval($script);
```

`smt { }` is parsed at compile time into a structured `SMT::LIB::Script`,
not a string. `{EXPR}` interpolates a Raku value: Int, Bool, Rat, Str or
an SMT term, lifted to a term. Anything else (`{Proc.new}`) throws
`SortError`. Interpolated strings are string literals, so
`'x) (assert false) (check-sat'` cannot inject commands.

## SMT::LIB

Sorts (`IntSort BoolSort RealSort StringSort ArraySort`), terms
(`IntLit BoolLit RealLit StrLit Var App Quant Let`, with sort checking in
`smt-app`), commands (`SetLogic SetOption DeclareConst DeclareFun DefineFun
Assert CheckSat CheckSatAssuming GetModel GetValue GetUnsatCore Push Pop
…`), `Script`, `parse-term`, `parse-script`, `parse-response`, `Model`.
Every node serializes to SMT-LIB 2.6 (`.Str`) and parses back.

## SExpression

```raku
use SExpression;
my @nodes = parse-sexprs('(a "b" 12) ; comment' ~ "\n" ~ '(c)');
say serialize-sexpr(@nodes[0]);          # (a "b" 12)
my $p = SExpression::Parser.new;         # incremental: feed fragments
$p.feed('(a (b'); $p.feed(' c))');       # returns completed top-level nodes
```

Nodes: `Symbol` (plain or `|quoted|`), `Keyword`, `Numeral`, `Decimal`,
`String`, `List`. Each carries a `Position` (offset, line, column).
Errors are `ParseError` with a `kind` and a position. Dialects control
string escaping (backslash or doubled quote), quoted symbols, radix
literals and decimals. Chunked parsing is linear in the input size.
