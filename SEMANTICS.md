# Semantics

This document defines what a PROVEN result means: which Raku programs the
verifier understands, and the formal meaning it gives them. It describes
**foundation `laws-foundation-0.5.0`**, tested against Rakudo v2026.09
(`Laws::Semantics::VERSION`, `RAKUDO-TESTED`).

The foundation is part of the trusted computing base. Every entry is
differentially tested against the running Rakudo and against Z3
(`xt/laws/01-semantics-differential.rakutest`). Each primitive is checked on
576 argument pairs, including zero, signs, native-width boundaries and big
integers. For each pair the test checks that the Raku result, the
foundation's evaluator and Z3's evaluation of the SMT lowering agree, and
that the precondition holds exactly when Raku does not fail.

## 1. Meaning of a law

```raku
law name(T1 $x1 where W1, …, Tn $xn where Wn) { BODY }
```

means: for all values `v1 … vn` that the signature accepts (types and
`where` clauses, as Rakudo would check them on a call), evaluating `BODY`
terminates without failure and yields `True`.

A law is PROVEN when the verifier has shown all of these:

1. **Premises are satisfiable**: some value is accepted. Otherwise the law
   is VACUOUS, which is not success.
2. **Safety**: evaluating `BODY` cannot fail. That covers division by zero,
   and the type checks Rakudo performs when calling a routine and when the
   routine returns.
3. **Admissibility** of every recursive routine the law depends on,
   transitively: it terminates on its whole domain and cannot fail.
4. **Truth**: under the premises, `BODY` is `True`.

Failures are counterexamples. A law whose evaluation dies on some accepted
input is REFUTED, with the failure reported.

**Total correctness is required.** A recursive routine is only given a
defining equation after its termination is proved. Without that it stays
uninterpreted and nothing can be concluded from its definition.

**Not modelled: resources.** Arbitrary-precision integers are modelled
exactly, as in Rakudo, but memory and stack are not. A law about a recursive
routine is proved for the mathematical function, and a Rakudo process can
still run out of memory evaluating it on enormous inputs.

Version history: 0.1.0 covered integers and Booleans (M2–M4). 0.2.0 added
finite lists, `IntList`/`BoolList` (M5), and objects of analysed classes
(M7, [docs/objects.md](docs/objects.md)). 0.3.0 adds `list.fold` for
accumulating `for` loops (M9). 0.4.0 adds exact rationals: `FatRat` as SMT
Real (M9; Rat is rejected because it degrades to Num, `experiments/m9/08`).
0.5.0 adds `Num` as IEEE 754 binary64 (SMT `Float64`, round to nearest even:
`+ - * /`, unary `-`, `abs`, `sqrt`, comparisons, `.isNaN`, Int promotion;
NaN, ±Inf and -0e0 are ordinary values, and division by zero is a
failure), lists of FatRat and Num elements (`FatRatList`, `NumList`),
read-only Arrays (`IntArray`, `BoolArray`: mutation is rejected, and holes
and laziness are excluded by the type), `Nat`, and `===`/`==` on Bools.
Strings: `AsciiStr` (ASCII without `"\r"`) as SMT `String`; on it graphemes
are code points, and the set is closed under `~`, `.substr`, `Int.Str` and
literals (`experiments/m9/10`). `.substr` outside `0..chars`, or with a
negative length, is a failure (X::OutOfRange). Hashes: `IntHash`, `StrHash`,
`BoolHash`, modelled as their pairs sorted by key (canonical, so SMT `=` is
`eqv`, and iteration order never enters the model). A missing key is a
precondition violation (Raku gives Any). Hash lemmas (get after set, set
twice, elems, merge, ...) are proved by structural induction over the
representation before use.

## 2. Supported subset (foundation 0.5.0)

### Types (parameters, results, quantified variables)

| written | meaning | premise |
|---|---|---|
| `Int:D` | mathematical integers ℤ | — |
| `UInt:D` | `subset UInt of Int where * >= 0` | `x >= 0` |
| `Bool:D` | `True`, `False` | — |

Types are recognised by **identity**: `Int` must resolve to CORE `Int`.

**Type objects (foundation 0.7.0).** `Int $x` and `Int:_ $x` admit a
defined Int or a type object; `Int:U $x` admits only type objects. The
same holds for `Bool`, `FatRat` and `Num`. Such a parameter's value is
`undef | some(v)` (an SMT datatype `Maybe.T`):

* `$x.defined` is `some?`. This requires that the receiver's class does
  not override `Mu.defined`.
* `$x // e` is `$x.defined ?? $x !! e`.
* `$x ~~ Int:D` is `$x.defined`, and `$x ~~ Int:U` is its negation. This
  applies only to the parameter's own type: `~~` against another type
  (`Bool:U`, a subclass) is UNSUPPORTED.
* Every other use of `$x` is its value, which requires `$x` to be
  defined. This is a safety obligation, so `$x.defined ?? $x + 1 !! 0` is
  fine. Raku only warns on `Int + 1` and computes 1, which the model
  treats as outside the modelled semantics: such a law is UNKNOWN, never
  PROVEN, and never REFUTED.
* Passing `$x` to a routine with a parameter of the same kind passes it
  as is; a defined value is passed as `some(v)`.
* `--> Int` (no `:D`) admits a defined Int, so a body returning one is
  accepted; `--> Int:U` is rejected.

There is **one** type object per type in the model. `Int $x` also admits
the type objects `Bool`, `IntStr` and user subclasses of Int. The
interpreted operations (`.defined`, `//`) cannot tell them apart, so the
operations that can (`.WHAT`, `===`, `~~` against another type,
`.^name`) are UNSUPPORTED. `with $x { … $_ … } else { … }` as a routine's
result is `$x.defined ?? (… $x …) !! …`. The first branch's `$_` is
the value; the else branch has no usable topic. `without` takes no else,
so its value is Empty on a defined argument and it is not a result. `Str` and collection types without `:D` remain
UNSUPPORTED.

`Int:D` also accepts instances of `Int` subclasses: `Bool`,
`IntStr`, and user subclasses. CORE integer operators act on their integer
value, so the integer model applies to them (assumption **A2**).

### Expressions

| Raku (must resolve to CORE) | primitive | precondition | meaning |
|---|---|---|---|
| integer literals | constant | | exact |
| `True`, `False` (CORE enum) | constant | | |
| `+ - *` on `Int` | `int.add/sub/mul` | | exact, arbitrary precision |
| prefix `-`, `abs` | `int.neg`, `int.abs` | | |
| `div` | `int.div` | divisor ≠ 0 | **floor** division (rounds toward −∞) |
| `mod`, `%` | `int.mod` | divisor ≠ 0 | result has the **sign of the divisor** |
| `%%` | `int.divisible` | divisor ≠ 0 | `a mod b == 0` |
| `max`, `min` | `int.max/min` | | |
| `== != < <= > >=` on `Int` | `int.eq/…` | | chains are conjunctions: `a < b <= c` is `a < b && b <= c` |
| `! not` on `Bool` | `bool.not` | | |
| `&& and`, `|| or` on `Bool` | `bool.and/or` | | short-circuit: the right side is only evaluated, and only needs to be safe, when needed |
| `C ?? A !! B` | `if` | `C` is `Bool` | only the taken branch is evaluated |
| `( E )` | | | |
| `my $v = E;` followed by an expression | `let` | | immutable local binding |
| `return E` | | | |
| calls of routines of the analysed modules | `call` | the callee's parameter constraints | |

Notes:

* `/` (Rat division) is **not** interpreted as integer division. It is
  UNSUPPORTED.
* `5 %% 0` in Raku returns a Failure that happens to be False in Boolean
  context. The foundation treats it as a failure (precondition violation),
  which is the conservative reading.
* `Bool == Bool` is numeric comparison in Raku. It is not in the
  foundation: write `?? !!` or `&&`/`||` instead.

### Routines

* `sub name(params --> Ret) { … }` in a `unit module`, with positional
  scalar parameters of the types above, and at most the trait `is export`.
* The body is a sequence of statements followed by a result: an
  expression, `return EXPR`, or a conditional whose branches are results.
  The conditional is `if c { … } elsif d { … } else { … }` (Bool
  conditions), or `with $x { … $_ … } else { … }` on a parameter that
  admits a type object. It is the corresponding `?? !!` (D-044). An `else`
  is required: without one the value is Empty when no branch runs. So
  `unless` and `without` are not results. The statements may be:
  * `my $x = EXPR;` (an untyped scalar local);
  * an assignment to such a local declared earlier in the same body:
    `$x = EXPR;`, `$x op= EXPR;` (op a supported, non-short-circuit
    infix), or `$x++`, `++$x`, `$x--`, `--$x` on an Int. An `if`/`unless`
    statement modifier with a Bool condition is allowed:
    `$x = v if c` means `$x = c ?? v !! $x`. Each assignment is a new
    binding (SSA). A reassigned variable must not appear in any closure,
    because a closure captures the container, not the value
    (`experiments/m9/02`);
  * `if c { … } elsif d { … } else { … }` or `unless c { … }` whose
    branches only assign to such locals (possibly with modifiers, or
    with nested `if`s). Each assignment is guarded by "its branch runs",
    `$x = g ?? v !! $x`. The conditions are bound once, in order, and a
    later one is evaluated only when the earlier ones are False. An
    untaken branch therefore changes nothing and evaluates nothing
    (D-045). No declarations, loops or container mutations are allowed
    inside branches;
  * `for SOURCE -> $e { … }` (or using `$_`), serial, where SOURCE is
    certainly not an item (`$xs.List`, `|$xs`, a list literal) and the body
    consists only of assignments, possibly guarded, to **one** earlier
    local holding an Int or a Bool. It means
    `fold(λ(acc, e). body, SOURCE, acc)`, visiting the elements in order.
  * `my @a = LIST;` and `my %h = HASH;`: local containers. The
    assignment copies the values into fresh containers, so `@a` and `%h`
    share nothing with what they were built from. They may then be
    mutated by statements, each a new value of the container (SSA,
    foundation 0.6.0):
    `@a.push(e)`, `@a.append(e)`, `@a.unshift(e)`, `@a.prepend(e)` (one
    element), `@a.pop`, `@a.shift` (the Array must not be empty:
    X::Cannot::Empty), `@a[i] = e` (`0 <= i <= @a.elems`: `i == elems`
    appends, a larger index would leave holes and is outside the modelled
    semantics), `@a[i] op= e`, `@a[i]++`, `%h{k} = e`, `%h{k} op= e`,
    `%h{k}++`, optionally with an `if`/`unless` modifier. `:=` binding,
    `:delete` and other methods are UNSUPPORTED;
  * `$p.a = e` (and `op=`, `++`, `--`) where `$a` is an `is rw` attribute
    and `$p` is a `my` variable initialized with `C.new(...)` in this body
    (a fresh object no one else holds). It is the object rebuilt with
    that attribute replaced, so the attribute's type and `where` checks
    apply (X::TypeCheck::Assignment). Mutating a parameter, or an object
    another variable may hold, is UNSUPPORTED;
  * **aliasing is excluded**: before a container's (or fresh object's)
    last mutation, a statement may read it only into an Int, Bool, Str,
    FatRat or Num value. A List, Seq or slip taken from an Array can share
    its element containers or be computed lazily (`(|@a,)` sees a later
    `@a[0] = …`; a `.map` sees a later push), and `my $q = $p` shares the
    object; these are UNSUPPORTED. An element assignment inside an
    expression (`($xs[0] = 7) + 0`) is UNSUPPORTED too.
* Any other statement, and any statement modifier elsewhere (a result, a
  declaration, a law body, a block, a `where` block), is UNSUPPORTED: a
  modifier changes the meaning of the statement.
* Non-recursive routines are inlined. Self-recursive routines are
  admissible when one integer parameter is non-negative and strictly
  decreases at every recursive call, under the call's path condition. The
  routine's parameter constraints, the path conditions, and the return
  constraints of recursive results (justified by well-founded induction)
  may be used to prove this. Mutual recursion is UNSUPPORTED.
* Return constraints (`--> UInt:D`) are part of the semantics: returning a
  value that violates them is a failure (Rakudo throws
  `X::TypeCheck::Return`).

### `where` clauses

* WhateverCode with exactly one `*` (`where * > 0`, `where 0 < * < 10`),
  or a block over `$_` (`where { $_ > 0 }`).
* Several `where` clauses on one parameter: Rakudo compiles them to
  `all(…)`, so each must hold.
* A clause may mention earlier parameters: `Int:D $y where * < $x`.
* Smartmatching against values (`where 5`) is UNSUPPORTED.

### Quantifiers in laws

`exists Int:D $y { P }` and `forall Int:D $y { P }`, with the same
parameter syntax (types and `where` clauses become premises). These are
logical quantifiers of the specification language: they do not exist at
run time, and laws using them are not reproduced in the sandbox.

## 3. Unsupported (reported as UNSUPPORTED, never guessed)

Methods and dispatch outside the class subset of docs/objects.md, multi
subs, user-defined or lexically overridden operators, Rat (it degrades to Num),
lazy or infinite lists, Ranges, outer lexicals, mutation
other than the statement-level reassignment above, `while`/`loop`/`repeat`,
`next`/`last`, loops with more than one accumulator, `hyper`/`race`,
exceptions and phasers, dynamic variables, I/O and every other effect,
optional, named and slurpy parameters, types other than those above,
smartmatching, junctions (except the `all` that `where` clauses compile
to), meta-operators, regexes, and compile-time constructs (these are
rejected before compilation; see SECURITY.md).

A law that depends, transitively, on an unsupported routine is UNSUPPORTED.
The diagnostic names the construct, its location and the capability that
would be needed.

## 4. Assumptions

* **A1. CORE is CORE.** The CORE setting's operators behave as tested. The
  pre-screen rejects `augment`, `MONKEY-*`, `use nqp` and other ways to
  modify them from analysed code. Code loaded in the same process at run
  time could still monkey-patch CORE. Such programs are outside the model.
* **A2. Int subclasses.** Values accepted by `Int:D` behave as their
  integer value under CORE integer operators.
* **A3. Purity.** The supported subset has no effects. Routines are
  analysed only if every construct in them is supported, and analysis
  never assumes purity of anything it cannot see. Imported routines are
  analysed from their source.
* **A4. Source = executed code.** Results are about the source files that
  were analysed. The cache and certificates are bound to source digests.
* **A5. Solver.** Z3 is trusted to answer `unsat` correctly (trust level
  `solver`). `sat` answers are never trusted: models are checked by exact
  evaluation. `laws verify` re-solves certified queries with z3 and cvc5
  (`cross-checked`; [docs/certificates.md](docs/certificates.md)).
* **A6. Derived lemmas.** The foundation lemmas (`elems >= 0`, and the
  accumulator generalization of folds) are proved by structural induction
  before use, never assumed.

## 5. Versioning

The foundation version takes part in every cache key. Changing the meaning,
precondition or lowering of any primitive requires a new version and
passing differential tests. Supporting a new Rakudo release requires
re-running `xt/laws/01-semantics-differential.rakutest` on it.
