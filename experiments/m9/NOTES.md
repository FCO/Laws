# Milestone 9 feasibility notes

## 01 — Z3 through NativeCall (`01-nativecall-z3.raku`)

| | Native (`Z3_eval_smtlib2_string`) | Process (pipe) |
|---|---|---|
| Trivial query, incl. `(reset)` | 0.12 ms | 0.83 ms |
| Error reply | returned as text when the error handler is unset; the context stays usable | `(error ...)` reply |

The pipe costs under 1 ms per query, while the Laws queries that matter
take 10 ms to seconds of solving. The process boundary also gives what the
native route cannot: a hard timeout (kill), crash containment (a Z3
assertion failure or segfault in-process takes the verifier down with it),
and memory limits. **Decision:** the process adapter stays the default and
the trusted route. A NativeCall backend would only be an optimisation for
large batches of trivial queries, which Laws does not produce. Not
implemented.

## 02 — Mutable locals (`02-mutable-locals.raku`)

| Fact | Consequence |
|---|---|
| A closure sees later reassignments (`{ $x * 10 }` gives 20 after `$x = 2`) | a reassigned variable may not appear in any closure; `for` bodies run at once and are exempt |
| `$y = Nil` on an untyped scalar gives `Any` | assigned values are always of the supported types (Int, Bool, List, objects), never Nil |
| `op=` is `$x = $x op e`; `$x++` adds 1 to an Int (on other types it calls `.succ`) | `op=` uses the CORE infix; `++`/`--` only on Int |
| Parameters are read-only | assignment to a parameter is UNSUPPORTED |

Implemented as SSA: each assignment is a fresh binding (`Laws::IR::Let`).

## 03 — Loops as folds

A serial `for` loop whose body only updates one accumulator is a left fold
(`list.fold:<E>:<A>`, foundation 0.3.0, differentially tested in
`t/laws/05`). With a fixed initial accumulator, the induction hypothesis
is too weak for the step case. This is the classic need for **accumulator
generalization**. For each fold, and each associative operator with
identity on its accumulator type (`+`/0 and `*`/1 on Int, `&&`/True and
`||`/False on Bool), the engine tries to prove

    forall caps, a, ys.  fold(ys, a) == a (op) fold(ys, identity)

by structural induction, with the hypothesis for every `a`. Only a proved
lemma is used. This proves sums, counts and all/any loops automatically
(`t/laws/97`). A loop whose accumulator is not such a homomorphism (a
running max/clamp) needs an inductive invariant, for instance
`forall a >= 0. fold(ys, a) >= 0`, which is not inferred: such laws stay
TIMEOUT/UNKNOWN and are not claimed.

The defunctionalized function of a lambda is keyed by the canonical form
of the lambda closed over its captured variables. Alpha-equivalent
lambdas, and the copies produced by inlining (captured parameters
substituted), then denote the same SMT function, so the lemmas apply to
them.

## 04 — Statement modifiers (a soundness fix)

`RakuAST::Statement::Expression` carries `condition-modifier` and
`loop-modifier`. They were ignored, so `$x == 1 if $x > 0` as a law body
would have been read as `$x == 1`. Every extraction site now requires a
plain statement (`plain-stmt`). Assignments interpret `if`/`unless`
exactly, and everything else is UNSUPPORTED (`t/laws/97`).

## 05 — E-graphs / equality saturation (investigation)

Where it would help: `Laws::Verifier::rewrite-goal` rewrites with one
library equation at a time, by first-order matching, and the automatic
fact selection hands quantified equations to Z3's E-matching. That is
already an e-graph (congruence closure) with heuristic instantiation.
Equality saturation (egg-style) would add a *complete* exploration of the
rewrites up to a bound, and extraction of the smallest equivalent goal,
before the SMT query.

Assessment:
* Soundness is unaffected, provided only proved equations are used and the
  final goal is still discharged by the solver: an e-graph can only propose
  a rewritten goal.
* Benefit is uncertain for the current corpus. Every failure seen so far
  (`clamp-nonneg`, nonlinear `sum-formula` variants) needs induction
  generalisation or nonlinear arithmetic, not equational search.
* Cost: a Raku e-graph, or an FFI to `egg` (Rust), which is not installed
  and would be new external code.

**Decision:** not implemented. Revisit when a corpus of laws fails only for
lack of equational reasoning.

## 06 — Lean feasibility (now implemented: `laws export-lean`, D-039, docs/lean.md)

Exporting a PROVEN-or-not law to Lean 4 is mechanically straightforward
for the foundation's fragment:

| Laws | Lean 4 |
|---|---|
| `Int`, `Bool`, `List.E` | `Int`, `Bool`, `List Int` / `List Bool` |
| recursive foundation functions, folds | structural recursion (`List.foldl`, `List.sum`) |
| routines with a decreasing measure | `termination_by` the same measure |
| objects (records) | `structure` |
| `div` / `mod` (Raku: floor division, result has the divisor's sign) | **not** `/` and `%` (Lean 4: Euclidean `Int.ediv`/`emod`); must map to `Int.fdiv`/`Int.fmod` |
| preconditions (div by zero, index range) | explicit hypotheses |

The main risk is a silent semantic mismatch like the `div`/`mod` one. An
export would need the same differential testing as the SMT lowering.
Lean would then act as an independent checker of the *statement*, with
proofs supplied by a human or by Lean automation. That is the most
independent trust level possible, beyond `proof-checked`.

**First decision (no Lean toolchain available then):** not implemented,
because an untested exporter would be a new unverified component.

**Now (Lean 4.37.1 installed):** implemented as `Laws::Lean` and
`laws export-lean`, outside the trusted path (D-039). Every exported
primitive is differentially tested against Raku's own operators, and the
definitions against the IR evaluator (`t/laws/9a-lean.rakutest`). Lean
checks the termination of each recursive definition, with the measure the
verifier found. Its automation (omega, simp_all, induction on lists)
proves part of the examples; the others are exported as statements.

## 07 — Bound invariants and lexicographic measures

* Bound invariants (D-027) make `running-max-nonneg` and `clamp-nonneg`
  PROVEN (`t/laws/97`, `examples/08`).
* Lexicographic pairs (D-028) admit Ackermann, two counters, and
  (list, counter) recursion. `ack(m, n) > n` stays UNKNOWN: it needs nested
  induction (`t/laws/96`).

## 08 — Rat and FatRat (`08-rat-semantics.raku`)

`1/2**63 * 1/3` is a **Num**. Rat arithmetic silently degrades to binary
floating point when a denominator exceeds 64 bits, so `(a*b)/b == a` fails.
Modelling Rat as SMT Real would be unsound, and Rat stays UNSUPPORTED, with
this reason. FatRat never degrades. It is foundation 0.4.0's exact-rational
type (SMT Real). Its operations are `+ - * /`, unary `-`, comparisons,
`FatRat.new(n, d)`, `Int.FatRat` and `.floor`, all differentially tested in
`t/laws/01` (including denominators beyond 2**64). An Int operand of FatRat
arithmetic is promoted as Raku does. A zero denominator (`FatRat.new(n, 0)`,
division by zero) is not a failure in Raku: the value behaves like ±Inf or
NaN. It is therefore a precondition, and when violated it is *unmodelled*:
never reported as a confirmed failure (`t/laws/93`). Counterexample values
are exact in JSON (`"1/4"`).

## 09 — Arrays and Hashes (`09-arrays-hashes.raku`)

Arrays and Hashes are mutable containers. Parameters alias the caller's
container (`f(@a)` can `push` to it), and binding aliases while assignment
copies. An Array is never `eqv` a List, and Hash iteration order is
unspecified. Giving them a value semantics would be unsound for exactly the
programs that use them. A sound model needs a heap with aliasing (separation
logic or an explicit store), which is a project of its own. **Decision:** not
supported. `IntList`/`BoolList` (immutable Lists) are the supported
collections, and an Array argument is rejected by `IntList`'s type check.
