# Contributing

## Setup

```
zef install --deps-only .
brew install z3        # or your platform's package; or set LAWS_Z3
prove6 -Ilib -j1 t xt   # t/ runs at installation, xt/ only here and in CI
```

End-to-end tests run the real solver. Mocked solver output
(`t/lib/fake-solver`) is used only for infrastructure tests of process
handling: timeouts, crashes, garbage, desync. It never serves as evidence
that verification works.

## Rules

* **Soundness first.** A change that can make a false law PROVEN is a
  bug, whatever else it improves. If the semantics of a construct is not
  established, report UNSUPPORTED.
* **Fail closed.** Unknown constructs, timeouts, solver errors and spurious
  models never become PROVEN.
* **No escape hatches** in the trusted path: nothing like `assume`,
  `admit` or `sorry`, and no placeholder commands that report success.
* **Tests alongside code.** Every new supported construct needs positive
  tests, negative tests (a false law about it is REFUTED or UNKNOWN), and
  a differential test when it adds a primitive to the foundation. Do not
  weaken or disable existing tests to make a change pass.
* **Foundation changes** (`Laws::Semantics`) bump `VERSION` and pass
  `xt/laws/01-semantics-differential.rakutest`.
* **Layering:** SExpression ← SMT::LIB ← SMT ← Laws. Lower layers never
  use higher ones (`t/00-layering.rakutest`).
* **Diagnostics** carry a source location, the construct, and the missing
  capability when something is unsupported.
* **Decisions** that affect architecture go in DECISIONS.md. Changes to
  the specification's fixed requirements need explicit approval.

## Layout

```
lib/SExpression.rakumod, lib/SMT*, lib/Laws/*   modules
bin/laws                                         CLI
resources/laws/                                  installed law libraries (Laws::Core)
t/sexpr t/smt t/laws                             tests; t/fixtures/ projects
examples/reference                               the reference example
experiments/m0                                   feasibility experiments (executable)
docs/                                            reference documentation
attic/prototype-0                                superseded prototype (kept for reference)
```
