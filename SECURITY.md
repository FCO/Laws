# Security and trust model

## What a PROVEN result trusts

The trusted computing base (TCB) of a PROVEN result:

1. **Rakudo's RakuAST frontend**: parsing and compile-time name
   resolution of the analysed sources.
2. **The extraction** (`Laws::Frontend::Extract`) from RakuAST to IR.
3. **The semantic foundation** (`Laws::Semantics`): meaning, preconditions
   and SMT lowering of each primitive. It is differentially tested; see
   SEMANTICS.md.
4. **VC generation and the proof engine** (`Laws::Verifier`,
   `Laws::ProofEngine`, `Laws::Lower`): obligations, induction,
   admissibility, unfolding instances, normalization.
5. **Z3**, for `unsat` answers.

These are **not** trusted: Z3's `sat` answers and models (always checked by
exact evaluation), the cache (authenticated and re-validated), proof
guidance (every step is a checked obligation), and lemmas (verified like
laws).

Reports state this as trust level `solver` ("solver-trusted … not
independently checked").

A law proved by a user-written Lean proof (`proofs/*.lean`, docs/lean.md)
has trust `lean`, and its dependents have `solver+lean`. In place of
items 4–5 above, such a result trusts the Lean kernel, which replays
every declaration, and **Laws::Lean's translation** of the law into a
Lean statement. The translation is differentially tested but not
verified. A Lean proof cannot use `sorry` or `axiom`: only Lean's three
standard axioms are accepted. Reports list these laws separately.
`laws check --no-lean` disables this path, so an agent cannot make a law
PROVEN by exploiting a translation bug where only solver trust is
accepted. Independent certificate checking is Milestone 8
and is not implemented. No result claims it.

## Threat model

Actors:

* **The user**, who writes implementations, laws and proofs and wants
  correct results.
* **Analysed code**, which may be hostile: third-party modules, or code
  written by an AI agent.
* **An AI coding agent** asked to make `laws check` pass. It may,
  accidentally or deliberately, try to satisfy verification by changing
  the verification environment instead of the implementation. The system
  is designed to resist this.

### T1. Code execution during verification

Raku runs code at compile time: `BEGIN`, `CHECK`, `constant`, traits,
`use` and its `EXPORT`, macros, slangs, `EVAL`, and more. `Str.AST`
**executes BEGIN-time code** (shown by `experiments/m0/01-begin-exec.raku`).
Therefore:

* Every source file goes through a **non-executing lexical pre-screen**
  (`Laws::Frontend::Lexer`) before any compiler API sees it. It rejects
  phasers that run at compile time (`BEGIN`, `CHECK`), `EVAL`,
  `EVALFILE`, `constant`, `enum`, `macro`, `quasi`, `slang`, `augment`,
  `supersede`, `need`, `require`, `import`, `no`, `MONKEY*`, `use` with
  arguments or adverbs, pragmas such as `lib`, `nqp` and `experimental`,
  traits other than bare `is export`, `does` and `but`, classes, roles and
  grammars, `CORE::`/`SETTING::` pseudo-packages, symbolic lookup
  `::(…)`, interpolating strings, heredocs, regexes, `q`/`qq`/`Q`
  quoting and `«»` quote-words. These words are also caught inside
  quote-words and variable names. Comments and Pod are recognised, so
  words inside them are harmless.
* `use` statements are **removed** before compilation and replaced by stub
  declarations of the imported module's exported signatures. Imported
  modules are analysed from source by the same pipeline. They are never
  loaded.
* Implementation modules are compiled under a private outer package name,
  so analyses do not share global symbols.
* Analysed code is **never run** during verification. The one exception is
  counterexample reproduction (T4), which happens in an OS sandbox.
* **Defence in depth: `laws check --isolated`** (macOS `sandbox-exec`; Linux `bwrap` with the minimal file system of T4).
  The whole verifier, including the compilation of analysed sources, runs
  under a profile that denies network access, starting programs other
  than Rakudo and the solvers, writes outside a private temporary
  directory, and reads in home directories other than the project, the
  Laws library and the toolchain. The verifier's library is copied into
  the private directory, so sandboxed code cannot write the verifier's
  precompiled modules. The cache (its secret is unreadable) and
  reproduction (sandboxes do not nest) are off in this mode. Tested by
  `t/laws/99-isolated.rakutest`, which checks every denial directly.
  This protects the **host** if the pre-screen misses something. It does
  **not** make the *results* trustworthy for hostile code: code running in
  the verifier's process could still influence its report. Hostile code is
  therefore still not supported.

Tests: `t/laws/30-security.rakutest`, `t/laws/03-frontend.rakutest`. A
marker-file test checks that rejected code does not run.

**Residual risk.** The pre-screen is a denylist over a tokenizer, not a
complete Raku parser. A construct that runs code at compile time and is
missing from the list would still be executed by `Str.AST`, in the
verifier's own process. To limit this, the tokenizer fails closed on
everything it does not recognise (unknown quoting constructs, unusual
variable forms, unterminated constructs), and the list covers every
compile-time execution mechanism documented for Raku 6.d. Analysing
untrusted code **in a separate sandboxed process** would remove the risk.
That is not implemented. Until it is, the verifier must not be advertised
as safe for analysing hostile code, and this document does not claim it is.

### T2. Weakening the specification instead of fixing the code

Mechanisms:

* **No escape hatches.** There is no `assume`, `admit`, `sorry`,
  `axiom`, `trust` or `postulate`: they are rejected with "proofs may not
  introduce unproved assumptions". There is no way to mark a law as
  proven, and no `by-smt`/`qed` placebo.
* **Proofs cannot change what they prove.** A proof inherits its target's
  signature and may not restate it. It cannot add premises or define laws.
  A lemma it introduces is verified like a law, and a false lemma is
  REFUTED rather than used. A proof may not use its own target, and
  circular use of theorems is detected.
* **Strict success.** Only PROVEN counts. VACUOUS (contradictory premises),
  UNKNOWN, TIMEOUT, UNSUPPORTED and ERROR all fail `laws check`. A project
  without laws does not pass.
* **Protected laws** (`laws protect`, `laws.lock`). This records a digest of
  every law statement and authenticates the file with an HMAC under a key
  kept outside the project (`LAWS_PROTECT_KEY` or
  `~/.config/laws/protect-key`). Afterwards, removing, renaming or changing
  any protected law, or editing `laws.lock`, makes `laws check` fail with
  ERROR.

  **Limits.** An agent that can read the key, or run `laws protect` as the
  user, can re-protect weakened laws. For protection against an agent,
  withhold the key from it: run the agent under another account, or keep
  the key only in CI. Alternatively, have CI compare `laws.lock` against
  the reviewed main branch. "Agents may not weaken protected laws without
  explicit authorization": the authorization is possession of the key.

### T3. Tampering with cached results

Cache entries (`.laws/cache`) are HMAC-authenticated under a per-user
secret (`LAWS_CACHE_SECRET` or `~/.config/laws/cache-secret`). They are
bound to everything a result depends on: verifier and foundation versions,
solver identity, limits, policy, Rakudo version, the proposition, the IR of
every definition used, the proof text, and the digests of every theorem
used, checked recursively. Forged, malformed or stale entries are ignored
and recomputed. They are never trusted. Only PROVEN and REFUTED results are
cached.

### T4. Counterexample reproduction

A confirmed counterexample is reproduced by running the law, as a Raku
routine with its own signature, against the real project modules. Without
an OS sandbox this does not happen: **an ordinary subprocess is not
considered sufficient isolation.**

* **macOS:** `sandbox-exec`. Network denied; process execution only
  inside the Rakudo installation; writes only to a fresh private
  directory; reads of `/Users`, `/etc`, `/Volumes` and `/var/root` denied,
  except the Rakudo installation and the private directory. Metadata
  (whether a file exists) remains visible. The environment is scrubbed and
  a wall-clock limit applies. Verified on this machine: home and `/etc`
  reads, network, exec and writes are denied.
* **Linux:** `bwrap` with every namespace unshared (no network) and a
  minimal file system: only the Rakudo installation and the shared
  libraries it links are present, read-only. Inside there is also a
  private writable directory, a fresh `/dev`, `/proc` and a private
  `/tmp`. No other program exists inside, so none can be started. Tested
  in CI on Ubuntu 24.04 (`.github/workflows/linux-sandbox.yml`,
  `t/laws/99b-sandbox-denials.rakutest`): writes outside the private
  directory, home reads, network and exec are denied, and
  counterexamples are reproduced under it. Ubuntu 24.04 needs
  `kernel.apparmor_restrict_unprivileged_userns=0` for bwrap to work.
  Lean proofs use the same mechanism with the Lean toolchain instead of
  Rakudo.
* **Otherwise:** reproduction is reported as "not attempted: no OS sandbox
  is available".

Only one recognised line of output is used (`TRUE`, `FALSE`, `FAIL <first
line of the exception>`, `REJECTED`).

`sandbox-exec` is deprecated by Apple but functional on this system. It is
not a hardened boundary against kernel exploits. Do not run reproduction
on code you would not run in such a sandbox.

### T5. Solver input injection

The SMT library builds commands from typed ASTs and serializes them.
Values interpolated into `smt { … }` are lifted to typed terms, never
spliced as text. A string that looks like `x) (assert false) (check-sat`
stays a string literal or symbol (`t/smt/04-dsl.rakutest`). Solver
responses are parsed structurally, and desynchronised or unparseable
sessions are discarded.

### T6. Resource exhaustion

Per-query timeouts (soft solver timeout plus a hard kill), and limits on
obligations, solver calls, unfolding and selected facts. Exceeding a limit
gives TIMEOUT or UNKNOWN, never PROVEN. There is no limit yet on source
size or on RakuAST memory use.

## Reporting vulnerabilities

Please report soundness bugs (a false law reported PROVEN) and isolation
escapes privately to the maintainers, with a minimal project that
reproduces them.
