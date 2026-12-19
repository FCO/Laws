# Trusted computing base audit (Milestone 8)

What must be correct for each reported outcome to be correct. Line counts
are for this release. The audit answers one question per component: *if
this code were wrong, could Laws report something false?*

## For PROVEN

| Component | Lines | Why it is trusted | What reduces the trust |
|---|---:|---|---|
| Rakudo (RakuAST, `.AST`) | external | the program analysed is the AST Rakudo produces | Laws analyses the real AST; it never re-parses Raku |
| `Laws::Frontend`, `…/Extract`, `…/Lexer`, `…/Source` | 2800 | translating Raku into the IR: a mistranslation proves a different program | fail-closed subset (anything unrecognised is UNSUPPORTED); pre-screen before any compilation; differential tests against real Raku (xt/laws/01, t/laws/05) |
| `Laws::Types` | 26 | the trusted list subsets are recognised by identity | tiny; loaded for real |
| `Laws::Semantics` (foundation 0.4.0) | 528 | the meaning of every Raku operation in SMT | versioned; every primitive is differentially tested against Rakudo; CORE methods are checked to be intact |
| `Laws::IR`, `Laws::Lower` | 744 | the logical form and its SMT-LIB lowering | canonical S-expressions, digests bound into certificates |
| `Laws::Verifier`, `Laws::ProofEngine` | 1330 | which obligations are generated (safety, termination, induction schemes, cases, rewriting), and normalization | every step of user guidance is re-checked; lemmas are proved, never assumed; the plain attempt uses no facts; there is no `assume`/`admit`/`sorry` |
| `SMT::LIB`, `SExpression` | 1262 | printing the queries exactly | sort-checked construction; round-trip tests |
| `SMT::Solver`, `…/Process`, `…/Z3`, `…/CVC5`, `SMT::Backend` | 450 | an `unsat` reply must not be misread | strict reply pairing (print-success), desynchronisation and crash detection, a timeout is never a result |
| z3 5.1.0 (and cvc5 1.5.0 when cross-checking) | external | `unsat` answers | `laws verify` re-solves with **both** solvers: `cross-checked` |
| `Laws::Cache` (cached results only) | 120 | a cache hit is reported without solving | entries are authenticated (HMAC, a secret outside the project) and keyed by digests of all inputs; reported as `cached`; `--no-cache`, `laws certify` and `laws verify` never use it |

About 7200 lines of Raku in the trusted path, plus Rakudo and the solvers.

## Not trusted for PROVEN

| Component | Role | Why it need not be trusted |
|---|---|---|
| solver models | counterexamples | re-evaluated exactly by `Laws::Eval` and confirmed by running the real code (`Laws::Reproduce`); otherwise UNKNOWN |
| `Laws::Eval`, `Laws::Reproduce` | REFUTED | trusted for REFUTED only: a wrong counterexample is confirmed by actually running the Raku code |
| `Laws::Evidence`, imported EVIDENCE.json | cross-check | never a proof: imported theorems are re-verified or reported stale |
| `.rakucert` files | certificates | untrusted input: digest, binding to current sources, and independent re-solving (docs/certificates.md) |
| `.rakuproof` guidance | strategy hints | every step is checked |
| `Laws::Manifest` (`laws.lock`) | protection of laws | integrity of the *specification*, not soundness: a weakened law fails `laws check` |
| `Laws::Report`, `Laws::CLI` | output | must report faithfully. Exit codes are tested: 0 only when everything is PROVEN |
| `Laws::Isolation` | security | not a soundness component, and **not a sandbox guarantee** (SECURITY.md) |

## For certificate validation (`laws verify`)

The validator (`Laws::Certificate`, 250 lines) trusts the same base: it
re-derives the queries with the frontend, the semantics and the verifier,
then re-solves them. VALID therefore means: *the current sources yield
exactly these obligations, and every installed solver refutes every one of
their negations*. At `proof-checked`, the solvers leave the trusted base:
every query has a cvc5 CPC proof that Ethos 0.3.0 checks against the CPC
signature of cvc5 1.5.0 (`Laws::ProofCheck`). Added to the base: Ethos, the
signature files (their digest is recorded in each certificate), and the
rewriting of a query into the form Ethos reads (`checkable-query`, about 40
lines): `define-fun-rec f` becomes `declare-fun f` plus the defining
equation `forall x. f(x) = body`, which is its SMT-LIB 2.6 meaning, and
`:named` annotations and options are dropped. A proof may use a subset of
the assertions. That is sound because Ethos checks every assumption
against the full query.

## Known gaps (honest list)

* The proof structure (induction schemes, case splits, normalization) is
  trusted verifier code. It is not replayed by an external checker.
* `cross-checked` shares the problem statement: a lowering error affects
  both solvers alike.
* Rakudo itself, and the semantics of the CORE operations, are assumed
  intact. Overrides of CORE methods visible to the analysed code are
  detected and rejected, but monkey-typing outside the analysed modules is
  out of scope.
