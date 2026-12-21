# Roadmap

Milestones are worked in order. Advanced features do not delay the
foundation. Current state: [STATUS.md](STATUS.md).

| # | milestone | state |
|---|---|---|
| 0 | Technical feasibility | done |
| 1 | Independent SMT infrastructure | done (z3 and cvc5 adapters) |
| 2 | Minimal formal verifier | done |
| 3 | Theorem infrastructure | done |
| 4 | Assisted proofs | done |
| 5 | Collections and higher-order reasoning | done |
| 6 | Ecosystem integration | done |
| 7 | Object-oriented verification | done |
| 8 | Independent verification evidence | done, including `proof-checked` (Ethos 0.3.0 on cvc5 CPC proofs) |
| 9 | Advanced verification | done; concurrency and type-object identity are out of scope by decision (below) |

## M9 items

| Item | State |
|---|---|
| Controlled mutable state | done: SSA over statement-level reassignment (D-024); local `my @a` / `my %h` containers (push, unshift, pop, shift, element assignment) and `is rw` attributes of fresh objects, aliasing rejected (D-040, foundation 0.6.0) |
| Loop invariants | done for accumulating `for` loops: proved accumulator-generalization lemmas and bound invariants (D-025, D-027). Other invariants: not inferred, no annotation language |
| Termination measures | integer parameters, list `.elems`, and lexicographic pairs of them (automatic; D-028) |
| More numeric theories | `Int ** literal`; FatRat (SMT Real, 0.4.0); Num as IEEE binary64 (SMT Float64, 0.5.0, D-034); `Nat`. Rat: rejected by design (degrades to Num, §08) |
| More collection semantics | `fold`; lists of Int, Bool, FatRat, Num; read-only `IntArray`/`BoolArray` (D-034). Hashes with AsciiStr keys (D-036); local mutable Arrays and Hashes (D-040) |
| Better theorem selection | relevance through reachable definitions; tiers (no facts, e-graph, each fact alone, all, all but one) (D-033) |
| Advanced automation | accumulator generalization; automatic structural and natural-number induction; structured induction (`base`/`step`); `by-contradiction` |
| Programmatic agent integration | `Laws::API`, docs/agents.md |
| NativeCall Z3 | done, opt-in: `--backend=z3-native` (D-035); the process stays the default |
| E-graphs | done: `Laws::EGraph` chooses ground instances of equational facts; the solver proves from them (D-033) |
| Lean feasibility | done: `laws export-lean` (D-039, docs/lean.md). Int, Bool and lists of them; Lean checks the definitions (termination included) and the statement, and its automation proves some laws. Outside the trusted path. User-written Lean proofs in `proofs/*.lean`, kernel-replayed, trust level `lean` (D-043) |
| Type objects | `Int $x`, `Int:U`, `Int:_` (D-042); `.defined`, `//`, `~~ T:D`/`T:U`, `with`/`else` (D-044). Out of scope by decision: `.WHAT`, `===` and `.^name`, which would tell apart type objects the model treats as one |
| Concurrency | **out of scope by decision**: no formal semantics. Having a solver backend is not a reason to claim it |

## Next steps

1. **Hostile-code result integrity.** `--isolated` (done) protects the
   host. Making results trustworthy for hostile code would need analysis
   in a separate sandboxed process *and* a validated IR exchange format,
   and even then the analysis output is only as good as the sandboxed
   process.
2. Invariants for folds beyond bounds and homomorphisms (the law's own
   property as the invariant), and `decreases` guidance in proofs.

Not planned (spec §27): a Lisp interpreter, a new language, a replacement
compiler or solver, an IDE, a hosted service, unrestricted theorem
admission.
