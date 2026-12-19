# Laws

Formal verification and automated theorem proving for Raku.

You write **laws** about your Raku code in `.rakulaw` files. `laws check`
proves them about the *actual implementation* with an SMT solver (Z3), or
explains why it could not. Proofs are automatic by default. When a law needs
help, you add short proof guidance in a `.rakuproof` file. Ordinary
`use MyModule;` is unaffected: verification has no runtime cost.

```raku
# lib/Example.rakumod
unit module Example;

sub double(Int:D $x --> Int:D) is export { $x + $x }

sub sum-to(UInt:D $n --> UInt:D) is export {
    $n == 0 ?? 0 !! $n + sum-to($n - 1)
}
```

```raku
# laws/Example.rakulaw
unit laws Example;
use Example;

law double-is-correct(Int:D $x) { double($x) == $x * 2 }
law double-is-even(Int:D $x) { double($x) %% 2 }
law double-is-additive(Int:D $x, Int:D $y) { double($x + $y) == double($x) + double($y) }
law sum-formula(UInt:D $n) { sum-to($n) == $n * ($n + 1) div 2 }
```

```raku
# proofs/Example.rakuproof
unit proofs Example;

proof sum-formula { induction $n; }
```

```
$ laws check
PROVEN      Example::double-is-additive   automatic
PROVEN      Example::double-is-correct    automatic
PROVEN      Example::double-is-even       automatic
PROVEN      Example::sum-formula          induction on $n

4 laws established.
0 unresolved.
Result: PASS
Trust: solver-trusted (z3 5.1.0; foundation laws-foundation-0.1.0; Rakudo 2026.09…); not independently checked.
```

Change `double` to `$x + $x + 1` and the first three laws are **REFUTED**.
Each comes with a counterexample, checked by exact evaluation and reproduced
against the real code in an OS sandbox:

```
REFUTED     Example::double-is-correct
    counterexample: $x = 0
      law:        double($x) == $x * 2
      evaluates:  False
      checked by: exact evaluation under foundation laws-foundation-0.1.0
      reproduced: confirmed against implementation (sandbox-exec sandbox): law evaluated to False
```

## What it guarantees

A law is **PROVEN** only when every verification condition is discharged:

* the premises are satisfiable; otherwise the law is VACUOUS;
* evaluating the law cannot fail: no division by zero, no violated
  parameter or return constraint;
* every recursive definition it uses terminates and cannot fail;
* the premises imply the conclusion.

The result holds for the Raku semantics described in [SEMANTICS.md](SEMANTICS.md),
against the source code that was analysed. Anything outside the supported
subset is reported as **UNSUPPORTED**, never guessed. The possible results
are PROVEN, REFUTED, UNKNOWN, UNSUPPORTED, TIMEOUT, VACUOUS, ERROR and
CANCELLED. Only PROVEN counts as success.

## Installation and requirements

* Rakudo 2026.09 or later (RakuAST is the default frontend). Older
  compilers are not supported: see [DECISIONS.md](DECISIONS.md#d-003).
* Z3 on `PATH`, or set `LAWS_Z3=/path/to/z3`. Tested with Z3 5.1.0 only.
* Raku modules: `JSON::Fast`, `Digest::SHA256::Native`, `Digest::HMAC`.

```
zef install --deps-only .
raku -Ilib bin/laws check --root=examples/reference
prove6 -Ilib -j1 t xt    # the test suite needs Z3; xt/ holds the slow tests
```

## Commands

| command | |
|---|---|
| `laws check [UNIT] [--law=NAME] [--format=json]` | verify; exit 0 only if every law is PROVEN |
| `laws list` / `laws search TEXT` | discovered laws and lemmas |
| `laws explain LAW` | obligations, strategies, facts used |
| `laws graph LAW` | theorems and definitions a law depends on |
| `laws dump-ir LAW` / `laws dump-smt LAW` | logical form / SMT-LIB queries |
| `laws export-lean LAW [--check]` | the law in Lean 4, optionally checked by Lean ([docs/lean.md](docs/lean.md)) |
| `proofs/*.lean` | optional proofs written in Lean of laws the solver does not prove (trust `lean`, [docs/lean.md](docs/lean.md)) |
| `laws protect` | protect current laws against later weakening (`laws.lock`) |
| `laws cache clear` / `laws watch` | cache maintenance / re-check on change |

See [docs/cli.md](docs/cli.md).

## The pieces

* **SExpression**: an S-expression reader and writer (incremental, with
  positions and structured errors).
* **SMT**: SMT-LIB 2.6 terms, scripts and responses (`SMT::LIB`), a
  persistent Z3 session, and a symbolic Raku API with an `smt { … }` DSL
  that interpolates values safely. It does not depend on Laws. See
  [docs/smt-api.md](docs/smt-api.md).
* **Laws**: the verifier (frontend, IR, semantic foundation, VC generation,
  proof engine), the cache, protected-law manifests, the CLI, and
  `Laws::Core::{Int,Bool,FatRat,Num,Str,List,Hash}`, a verified library of laws about
  the CORE types (121 laws, all PROVEN).

## Documentation

* [ARCHITECTURE.md](ARCHITECTURE.md): components and data flow
* [SEMANTICS.md](SEMANTICS.md): the supported Raku subset and its formal meaning
* [SECURITY.md](SECURITY.md): threat model, including AI agents, and isolation
* [STATUS.md](STATUS.md): what works today, milestone by milestone
* [ROADMAP.md](ROADMAP.md), [DECISIONS.md](DECISIONS.md), [CONTRIBUTING.md](CONTRIBUTING.md)
* [docs/](docs/): language reference, proof strategies, CLI, SMT API,
  distribution, trust model, limitations, examples
