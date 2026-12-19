# Architecture

```
                     ┌──────────────────────────── Laws ────────────────────────────┐
 .rakulaw ─┐         │  Frontend                 IR           Verifier               │
 .rakuproof├─ Lexer ─┤  (pre-screen, desugar) ─▶ typed     ─▶ VC generation ─┐      │
 .rakumod ─┘         │  RakuAST extraction        logic IR      (safety,       │      │
                     │        ▲                                  termination,   ▼      │
                     │  Semantics (TCB):  CORE op ⇄ primitive    induction)  ProofEngine
                     │  meaning, preconditions, SMT lowering ◀──────────────  (normalize,
                     │                                                         facts, unfold)
                     │  Eval (exact evaluation)  Reproduce/Isolation (sandbox)     │
                     │  Cache (HMAC, dependency digests)  Manifest (laws.lock)     │
                     │  Report (human / laws-report/1 JSON)  CLI (bin/laws)        │
                     └─────────────────────────────────────────────────────────────┼──┘
                                                                                   ▼
                     ┌──────────── SMT ────────────┐   ┌──────── SMT::LIB ───────┐
                     │ SMT::Solver (sessions,      │──▶│ sorts, terms, commands,  │──▶ SExpression
                     │ scopes, timeouts, models)   │   │ scripts, responses       │
                     │ SMT::Solver::Z3 (process)   │   └──────────────────────────┘
                     │ SMT (operators, smt{} DSL)  │
                     └─────────────────────────────┘
```

Dependencies point one way: Laws → SMT → SMT::LIB → SExpression.
`t/00-layering.rakutest` enforces this. Nothing depends on Red or
RedSourcing.

## Data flow of `laws check`

1. **Discovery** (`Laws::Frontend::Project.load`). Finds `laws/**.rakulaw`,
   `resources/laws/**.rakulaw`, `proofs/**.rakuproof`, plus META6
   `provides-laws` and `provides-proofs`. Units are matched by name:
   `unit proofs X` guides `unit laws X`.
2. **Lexical pre-screen** (`Laws::Frontend::Lexer`). Every source file is
   tokenized by a non-executing tokenizer, and rejected if it contains
   anything that runs code or changes parsing at compile time: phasers,
   `EVAL`, `constant`, traits, `use` with arguments, symbolic lookups, and
   so on. See SECURITY.md. Only then is the file given to the compiler.
3. **Desugaring** (`Laws::Frontend::Source`). Law files become ordinary Raku
   for analysis: `law n(sig) { body }` becomes `sub LAWS-law-nK-n(sig) { body }`,
   and quantifiers become marker calls. Imports become stub declarations of
   the imported module's exported signatures. Imported modules are never
   loaded. A `Rewrite` records every edit, so diagnostics point at the
   original source.
4. **Semantic extraction** (`Laws::Frontend::Extract`). The desugared source
   is parsed with `Str.AST` and RakuAST nodes are translated to IR. Every
   operator and routine is identified by *compile-time resolution*:
   `infix:<+>` is interpreted only if it resolves to the very same object as
   `&CORE::infix:<+>`. User-defined or shadowed operators are UNSUPPORTED.
   Implementation modules are compiled under a private outer package
   (`LAWS-ISOLATEDn::Name`), so analyses never share global symbols.
5. **IR** (`Laws::IR`). Typed expressions (Const, Var, Prim, Call, If, Let,
   Lambda) and propositions (Holds, And, Or, Not, Implies, ForAll, Exists),
   with locations and provenance. Provides substitution with capture
   avoidance, free variables, alpha-equivalence, deterministic
   serialization, dependencies and type checking.
6. **Semantic foundation** (`Laws::Semantics`, part of the trusted base).
   Gives each supported CORE operation a primitive, with its Raku
   signature, precondition, SMT lowering and exact evaluator. It is
   versioned (`laws-foundation-0.1.0`) and differentially tested against
   Rakudo and Z3 (`xt/laws/01-semantics-differential.rakutest`).
7. **Verification conditions** (`Laws::Verifier`). For each theorem: premise
   satisfiability, failure-freedom (safety) along path conditions,
   admissibility of recursive definitions (termination by a decreasing
   non-negative integer measure, plus failure-freedom of the body), and the
   main goal. Proof guidance (`using`, `unfold`, `rewrite`, `cases`, `have`,
   `witness`, `contradiction`, `simplify`, `induction`) turns the main goal
   into justified sub-goals.
8. **Proof engine** (`Laws::ProofEngine`). Normalizes and inlines
   non-recursive definitions. It selects established theorems as facts,
   deterministically, by shared symbols. It adds bounded ground unfolding
   instances of recursive definitions (sound only after admissibility),
   lowers everything to SMT-LIB, and asks Z3 whether the negated goal is
   satisfiable. UNSAT means PROVEN; the unsat core records which facts were
   used.
9. **Counterexamples**. A SAT model is not trusted as is. It is evaluated
   exactly against the law (`Laws::Eval`), and only a confirmed evaluation
   to False or to a failure makes the law REFUTED; anything else is
   UNKNOWN. Confirmed counterexamples are then reproduced against the real
   modules by running the law as a Raku routine with its own signature in an
   OS sandbox (`Laws::Reproduce`, `Laws::Isolation`).
10. **Reporting, caching, protection**. The report comes as human-readable
    text or versioned JSON. The cache (`Laws::Cache`) stores
    HMAC-authenticated results keyed by everything a result depends on,
    including the digests of the theorems it used, so invalidation is
    transitive. `laws.lock` (`Laws::Manifest`) protects law statements
    from silent change.

## Components and files

| module | role |
|---|---|
| `SExpression` | reader/writer, incremental `Parser`, dialects, positions |
| `SMT::LIB` | sorts, typed terms, commands, scripts, response parsing, typed `Context` |
| `SMT::Backend` | `Status` enum, `Backend` role, `Reply`, capabilities |
| `SMT::Solver::Z3` | persistent `z3 -in -smt2` process: timeouts, cancellation, crash handling |
| `SMT::Solver` | user-facing session: declarations, `assert`, `check`, `model`, `scope` |
| `SMT`, `SMT::Connectives` | Raku operators on terms, `smt { … }` slang |
| `Laws::Frontend::{Lexer,Source,Extract}`, `Laws::Frontend` | pre-screen, law/proof syntax, RakuAST → IR, project model |
| `Laws::IR`, `Laws::Semantics`, `Laws::Lower`, `Laws::Eval` | logic, foundation, SMT lowering, evaluation |
| `Laws::ProofEngine`, `Laws::Verifier` | discharge of goals; theorem-level verification |
| `Laws::Reproduce`, `Laws::Isolation` | sandboxed counterexample reproduction |
| `Laws::Cache`, `Laws::Manifest`, `Laws::Report`, `Laws::CLI` | infrastructure |

The theorem registry is the `Project` (all discovered theorems by identity,
with units, exports and imports) together with the verifier's results and
recorded dependencies. `laws list`, `search` and `graph` query it. A
persistent, cross-distribution registry is Milestone 6 work.
