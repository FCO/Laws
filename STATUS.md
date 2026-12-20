# Status

Last updated 2026-12-18. Environment: Rakudo v2026.09-198 (MoarVM 2026.09),
Z3 5.1.0, cvc5 1.5.0, macOS (`sandbox-exec`); Linux `bwrap` in CI.

Test suite: `prove6 -Ilib -j1 t xt` (zef runs only `t/`; the six slowest files are in `xt/`). 41 files, 1056 tests, all passing, all
end-to-end tests run against real Z3. Run serially (`-j1`): parallel runs
can race on precompilation.

Legend: ✅ done and tested · ◐ partial (see note) · ✗ not started

## Milestone 0 — Technical feasibility ✅

| deliverable | state | evidence |
|---|---|---|
| RakuAST investigation | ✅ | `experiments/m0/02-05`, [docs/m0-feasibility.md](docs/m0-feasibility.md) |
| Slang and parser experiments | ✅ | `experiments/m0/slang/` (lexically scoped slang works; `smt { }` DSL built on it) |
| Source extraction experiments | ✅ | `experiments/m0/03-shapes.raku`, `05-more-shapes.raku` |
| Z3 process integration | ✅ | `SMT::Solver::Z3`, `t/smt/02-z3-session.rakutest` |
| Distribution resource experiment | ✅ | zef keeps custom META fields; installs only `resources/` (D-004) |
| Initial threat model | ✅ | SECURITY.md (`.AST` executes BEGIN: `experiments/m0/01-begin-exec.raku`) |
| Supported Rakudo version policy | ✅ | D-003: ≥ 2026.09 |
| Initial semantic subset | ✅ | SEMANTICS.md |

## Milestone 1 — Independent SMT infrastructure ✅

S-expressions (incremental, positions, errors, round-trip, linear-time
chunked parsing), the SMT-LIB AST, parser and serializer, typed terms with
sort checking, a persistent Z3 session (print-success synchronisation),
distinct statuses (SAT, UNSAT, UNKNOWN, TIMEOUT, CANCELLED, UNSUPPORTED,
ERROR, PROCESS-FAILURE), push/pop and `scope` (restored on exceptions),
soft and hard timeouts, cancellation, crash and desync handling, stderr
capture, capability discovery, models, the symbolic API (no Bool
coercion), and the `smt { }` DSL with typed interpolation.

The library works without Laws: `t/00-layering.rakutest`, and `t/smt/*`
does not load Laws.

* cvc5 adapter ✅ (Milestone 8): `SMT::Solver.new(:backend<cvc5>)`. It shares
  the process protocol (`SMT::Solver::Process`) with the Z3 adapter.

## Milestone 2 — Minimal formal verifier ✅

The reference example's first three laws are PROVEN with no proof file.
The mutation `$x + $x + 1` is REFUTED with counterexamples, confirmed by
evaluation and reproduced in the sandbox. Unsupported semantics are
reported with locations and capabilities (`t/laws/10-*`, `20-*`, `40-*`).

## Milestone 3 — Theorem infrastructure ✅ (registry ◐)

| deliverable | state | note |
|---|---|---|
| where constraints | ✅ | single-`*`, topic blocks, chains, multiple clauses, dependent clauses |
| Premise satisfiability | ✅ | VACUOUS |
| Theorem registry | ◐ | in-memory (Project and verifier results): list/search/graph. No persistent or cross-distribution index yet (M6) |
| Exported laws | ✅ | `is export`; imported by `use Unit;` in law files |
| Dependency graph | ✅ | definitions and theorems per result; `laws graph` |
| Automatic theorem selection | ✅ | deterministic: imported exported theorems, plus earlier theorems of the same unit (`t/laws/60-reuse.rakutest`) |
| Justified rewriting | ✅ | `rewrite &law`; premises of the rule become obligations |
| Laws::Core | ✅ | `resources/laws/Laws/Core/`: Int (24), Bool (13), FatRat (13), Num (15), Str (27), List (14), Hash (15), all PROVEN (`xt/laws/70-core.rakutest`) |
| Dependency-aware cache | ✅ | transitive; HMAC-authenticated |

## Milestone 4 — Assisted proofs ✅

The complete reference example is PROVEN (sum-formula by induction;
termination of `sum-to` established). Supported: proofs inherit
signatures, no `by-smt`, lemmas (verified automatically), `exists` and
`forall`, induction (plain and structured base/step), `unfold`, `cases`
(exhaustiveness checked), `have`, `witness`, `using`, `rewrite`,
`contradiction`, `simplify`, and automatic discharge of remaining
obligations. Invalid guidance is rejected: wrong witnesses, non-exhaustive
cases, induction on a possibly negative variable, self-use, circular
lemmas, `assume` and similar (`t/laws/50-proofs.rakutest`,
`30-security.rakutest`). Automatic induction is tried when no proof is
given.

Limitations: termination needs one decreasing non-negative integer
parameter (no lexicographic or user-supplied measures); there is no mutual
recursion; induction is natural-number induction only.

## Milestone 5 — Collections and higher-order reasoning ✅

Finite immutable lists of `Int`/`Bool`, written `IntList $xs` / `BoolList $xs`
(trusted subsets from `Laws::Types`, interpreted by identity). They are
encoded as an SMT datatype `nil | cons` with recursive foundation functions
(foundation 0.2.0; 0.3.0 adds `fold`). The supported operations are:

* `elems`, prefix `+`, indexing (range precondition), `k..*` slices;
* `(|$a, |$b)` list literals, `reverse`, `.sum`, `[+]`/`[*]` over
  non-itemized operands, `eqv`;
* `map`/`grep`/`reduce` over supported lambdas with captured variables
  (defunctionalized).

Proving uses structural induction (automatic), lemmas proved in the
foundation (`elems ≥ 0`, used as ground instances), and `Laws::Core::List`
(14 laws, all PROVEN).

* Acceptance: `t/laws/05-collections-differential.rakutest` compares Raku,
  the evaluator and Z3 on every primitive.
* `xt/laws/80-collections.rakutest` checks:
  * a custom transformation (`palindrome`) is established with automatically
    selected Core theorems;
  * lazy and effectful operations (ranges, `lazy`, mutation, `Int:D @xs`,
    look-alike subsets) are rejected with reasons;
  * itemization (`[+] $xs`), Seq versus List, and an index past the end
    (Any, never a counterexample) follow Raku.

## Milestone 6 — Ecosystem integration ✅

* ✅ Versioned JSON diagnostics (`laws-report/1`), exit codes for CI,
  `ci/github-actions.yml`, [docs/ci.md](docs/ci.md).
* ✅ Installed distributions: law units and modules are resolved from
  `$*REPO` (zef installations, `inst#` repositories); `provides-laws`,
  `provides-proofs`, `laws-evidence`.
* ✅ Separately published theorem libraries; cross-distribution theorem use;
  imported theorems are re-verified, never trusted.
* ✅ `laws evidence` writes `EVIDENCE.json`; stale or malformed evidence is
  rejected (`stale-evidence`).
* ✅ Protected specifications cover imported laws: installing a weakened
  library fails a protected project.
* Acceptance: `t/laws/90-distributions.rakutest`. Two independent
  distributions are installed with zef and used by a third project; the test
  also covers verification after installation, stale evidence and a
  weakened library. See [docs/distribution.md](docs/distribution.md).

## Milestone 7 — Object-oriented verification ✅

This milestone covers:

* immutable classes: typed attributes with `is required` or closed defaults,
  and `where` invariants;
* the default constructor, with construction failures modelled;
* methods, including `self`, `$!a`, `$.a` and private methods;
* roles with methods, composed into classes;
* exact-class dispatch;
* role laws, verified per class that does the role.

Inheritance, mutation of shared objects, custom construction, object-valued
attributes and open-world dispatch (`Point:D` without an exact class) are
UNSUPPORTED, with reasons. Acceptance is `t/laws/85-objects.rakutest`: valid
classes establish their role laws, an invalid class is REFUTED with a
reproduced counterexample, and dynamic behaviour outside the subset is
reported accurately. See [docs/objects.md](docs/objects.md) and
`experiments/m7/`.

## Milestone 8 — Independent verification evidence ✅

* cvc5 1.5.0 adapter, tested in `t/laws/95-certificates.rakutest`.
* Proof formats investigated (`experiments/m8/`): z3 proofs have no checker;
  cvc5 refuses Alethe for Laws queries; CPC proofs are checked by Ethos 0.3.0
  (the exact checker commit cvc5 1.5.0 pins).
* `.rakucert` (`laws-cert/1`) via `laws certify`. Certificates are bound to
  the proposition, the definitions, the classes, the foundation and the
  exact queries.
* `laws verify` validates a certificate independently. It checks the digest,
  re-derives the queries from the current sources, re-solves every query
  with z3 and cvc5 in fresh processes, and validates dependencies
  recursively. Modified, stale or relabelled certificates are REJECTED, and
  so are proof objects without an installed checker.
* **`proof-checked`** (`Laws::ProofCheck`): `laws certify` asks cvc5 for a
  CPC proof of every query and has Ethos check it with `--reference=<query>`
  (every assumption must be an assertion of the query) and
  `--require-proof-of-false`. Only the answer `correct` counts:
  `incomplete` (a `trust` step) does not. `laws verify` re-checks every proof
  against the query derived *now*. Tampered proofs, proofs of another query
  and proofs without a checker are REJECTED (`t/laws/95`). The standard
  library: Int, List, Bool and FatRat (65 laws) certify at `proof-checked`
  (for nonlinear steps the proof uses a subset of the assertions, still
  checked against the full query). Num (15) stops at `cross-checked`:
  cvc5's floating-point proofs have `trust` steps (docs/certificates.md).
* Certificates as replay hints (D-038): `laws check` and `laws verify`
  rebuild each certified query and solve it only if identical, skipping
  the proof search; forged or stale hints change nothing
  (`t/laws/95-certificates.rakutest`). The standard library's
  certificates are installed with Laws (`resources/certs/`).
* TCB audit: [docs/tcb.md](docs/tcb.md). Format: [docs/certificates.md](docs/certificates.md).

## Milestone 9 — Advanced verification ✅ (scope: see ROADMAP.md)

* **Mutable containers and objects (D-040, foundation 0.6.0):** local
  `my @a` / `my %h` (push, unshift, pop, shift, `@a[i] = v`, `%h{k} = v`,
  op=, ++) and `is rw` attributes of objects built in the same body, as
  SSA values; aliasing (slips, lazy maps, a second variable for an object)
  is rejected. Law bodies may contain statements. Array lemmas (store,
  init) are proved by induction. `xt/laws/94-containers.rakutest`.
* **Lean proofs (D-043):** `proofs/*.lean` theorems of `«law».statement`
  (generated), compiled in the sandbox and replayed by the Lean kernel;
  standard axioms only; trust level `lean`, `--no-lean` to disable.
  `t/laws/9c-lean-proofs.rakutest`.
* **Type-object parameters (D-042, foundation 0.7.0):** `Int $x`,
  `Int:_ $x` and `Int:U $x` (and Bool, FatRat, Num) as `undef | some(v)`,
  with `.defined` and `//`; other uses require a defined value.
  `t/laws/93-maybe.rakutest`.
* **Soundness fix (D-041):** an element assignment inside an expression
  (`($xs[0] = 7) + 0`) was read as a read; it is now rejected.
* **Controlled mutable state:** statement-level reassignment of locals
  (`=`, `op=`, `++`/`--`, guarded by `if`/`unless`) as SSA. Captured
  variables are rejected (`experiments/m9/02`).
* **Loops:** serial `for` loops with one accumulator become
  `list.fold` (foundation 0.3.0, differentially tested). Proofs use
  automatically *proved* accumulator-generalization lemmas.
* **Soundness fix:** statement modifiers were ignored. They are now
  rejected or interpreted exactly, at every site (D-026).
* **Bound invariants for loops** (running max, clamps): proved lemmas.
* **Lexicographic termination measures** (Ackermann):
  `t/laws/96-termination.rakutest`.
* **Numeric:** `Int ** literal` (0..16), and exact rationals: `FatRat` as SMT Real
  (foundation 0.4.0), differentially tested, `t/laws/93-rationals.rakutest`.
* **`laws check --isolated`:** the verifier runs under the OS sandbox,
  with each denial tested in `t/laws/99-isolated.rakutest`.
* **Agent integration:** `Laws::API` and docs/agents.md.
* **Lean 4 export** (`laws export-lean`, D-039, docs/lean.md), outside
  the trusted path. Lean checks the exported definitions (termination
  included), their failure-freedom and the statement. Over the 56 example
  laws, Lean's automation proves 17 of the 39 PROVEN ones, accepts all
  of them, and proves none of the REFUTED ones
  (`t/laws/9a-lean.rakutest`, `xt/laws/9b-lean-examples.rakutest`).
* **Investigated, decisions recorded** (`experiments/m9/NOTES.md`):
  NativeCall Z3, e-graphs.
* **Not claimed:** concurrency, general loop invariants, Rat/Num, Arrays.
* Tests: `xt/laws/97-state-and-loops.rakutest`, `t/laws/98-api.rakutest`,
  and fold cases in `t/laws/05`.
* Examples: `examples/01`–`11`, with verified results in
  `examples/README.md`.

## Known limitations and risks

* The pre-screen is a denylist (SECURITY.md T1). Analysis runs in-process
  after it, so the verifier is not advertised as safe for hostile code.
* Linux `bwrap` isolation is tested in CI (Ubuntu 24.04) for
  reproduction and Lean proofs. `laws check --isolated` (the whole
  verifier under the sandbox) is still macOS-only.
* Rakudo precompilation can fail with "duplicate definition of symbol"
  when the same modules are compiled under different repository chains
  (e.g. with a different `HOME`). Clearing `lib/.precomp` fixes it.
* `laws watch` polls file modification times (no OS notifications).
* Unrelated pre-existing material is kept: `attic/prototype-0/` (the
  earlier string-based prototype, superseded), `examples2/`, and the
  `experiments/*.raku` scripts from before M0.
