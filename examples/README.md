# Examples, by level

Run any of them with `laws check --root=examples/<dir>`. The expected
result of every law is listed below; each was obtained by actually running
the verifier (z3 5.1.0).

| Level | Directory | Topic |
|---|---|---|
| 1 | `01-basics` | one-line integer laws, proved automatically |
| 2 | `02-conditionals` | branches, `where` premises, UInt, failure-freedom of `div` |
| 3 | `03-recursion` | recursive routines: termination measures, automatic induction |
| 4 | `04-assisted-proofs` | `.rakuproof` guidance (cases, induction, `using`, witnesses) |
| 5 | `05-finding-bugs` | every law REFUTED, with counterexamples reproduced in Raku |
| 6 | `06-lists` | `IntList`, `map`/`grep`/`sum`, slips, structural induction |
| 7 | `07-objects` | immutable classes, role laws checked per class, exact-class parameters |
| 8 | `08-state-and-loops` | reassigned locals, `for` loops as folds, accumulator lemmas and bound invariants |
| 9 | `09-theorem-library` | a distribution publishing laws, used by another after installation |
| 10 | `10-certificates` | `laws certify` / `laws verify`, tampering, trust levels |
| 11 | `11-rationals` | exact rationals (FatRat), why Rat is rejected |
| — | `reference` | the reference example of the specification (README) |

## Verified results (`laws check --no-cache`)

| Example | PROVEN | REFUTED | Not established |
|---|---|---|---|
| 01-basics | 5 | – | – |
| 02-conditionals | 7 | – | – |
| 03-recursion | 6 (4 by automatic induction, 1 guided) | – | – |
| 04-assisted-proofs | 7 (cases, rewrite, witness, guided induction) | – | – |
| 05-finding-bugs | – | 4 (precedence, division by zero, logic, return type), all reproduced in Raku | – |
| 06-lists | 8 (6 by structural induction) | `reverse-is-identity`: `(3, 2)` | – |
| 07-objects | 6, including the role law for `Box` and `Segment` | `size-nonnegative[Delta]`: `Delta.new(:a(1), :b(0))`, reproduced | – |
| 11-rationals | 3 (exact FatRat arithmetic, floor) | `cents-exact`: `FatRat.new(1, 200)`, reproduced | – |
| 08-state-and-loops | 6 (loops via proved accumulator lemmas and bound invariants, incl. the running max) | `count-even-is-half`: `(0,)` | – |
| 09-theorem-library | 2 (after installing Parity); `handshakes-formula` uses the installed `Parity::tri-closed` | – | without the installation: ERROR (module not found) |
| 10-certificates | all certificates of 01-basics VALID, `cross-checked` | – | weakened law / changed implementation: REJECTED |
