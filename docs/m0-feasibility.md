# Milestone 0: feasibility record

Environment: Rakudo v2026.09-198-g50379ea28a (Raku v6.d, MoarVM
2026.09), Z3 5.1.0, macOS. All experiments are executable (`raku
experiments/m0/NN-*.raku`). This supersedes `experiments/m0-notes.md`.

## RakuAST: the actual APIs used

* `Str.AST` (after `use experimental :rakuast`) returns a
  `RakuAST::StatementList` and **executes BEGIN-time code**
  (`01-begin-exec.raku`: "BEGIN executed during .AST: True"). This drives
  the pre-screen design (D-002).
* RakuAST is the default frontend on this Rakudo, so `.AST` is the tree
  the compiler compiles.
* **Resolution** (`02-resolution.raku`, `04-identity.raku`). After `.AST`:
  * `$apply-infix.infix.resolution` is a
    `RakuAST::Declaration::External::Setting` for CORE operators, and its
    `.compile-time-value === &CORE::infix:<+>`;
  * it is a `RakuAST::Sub` for user-declared operators and subs, and a
    `VarDeclaration::Implicit::Constant` when a user `multi` is in scope;
  * `RakuAST::Var::Lexical.resolution` is the parameter target or variable
    declaration;
  * type names resolve to their type objects (`Int`, `UInt` as a subset).
* **Shapes** (`03-shapes.raku`, `05-more-shapes.raku`). `unit module X`
  gives a `RakuAST::Module` with `.body.body.statement-list.statements`.
  Parameters have `.target.name`, `.type` (`Type::Definedness` with
  `base-type` and `definite`, `Type::Simple`, `Type::Setting`) and `.where`
  (an expression, with `WhateverCode::Argument` leaves; several clauses
  become `all(…)`). `signature.returns` is the return constraint. `True`
  is a `Term::Enum`. `max` is an `ApplyListInfix`. Chained comparisons are
  nested `ApplyInfix`. `origin.from/.to` are character offsets. Routines
  declared later still resolve. An undeclared routine throws
  `X::Undeclared::Symbols`.

## Slang

`experiments/m0/slang/`: `$*LANG.define_slang('MAIN', grammar.^mixin(G),
actions.^mixin(A))` in `sub EXPORT` works and is lexically scoped (`use.raku`
and `nouse.raku`). Actions receive an NQP match, so they use `$/.hash` and
`nqp::` ops. `EXPORT` must be at the top level (not inside `unit
module`). Importing new operators afterwards discards the slang (D-006).
The `smt { }` DSL is built this way. Law files do not need a slang
(D-005).

## Z3

A persistent `Proc::Async('z3', '-in', '-smt2')` session works with
`print-success` for synchronisation. Implemented and tested in
`SMT::Solver::Z3` (`t/smt/02`, `t/smt/03`).

## Distribution

zef keeps custom META6 fields (`provides-laws`) and installs `resources/`
under hashed names, readable through `$dist.content(…)`. It does not
install a top-level `laws/` directory (D-004).

## Semantics findings (encoded in the foundation)

`div`, `mod` and `%` are floor operations (sign of divisor). Division by
zero gives a lazy `Failure` (`X::Numeric::DivideByZero`). `5 %% 0` is a
Failure that is False in Boolean context. `Bool` and `IntStr` are `Int`
subclasses. In Raku identifiers, `-` cannot be followed by a digit, so
generated names use `-n1-`.

## Unsupported assumptions, documented

The pre-screen is a denylist (SECURITY.md T1). Rakudo-version sensitivity
of RakuAST is handled by D-003. Resources are not modelled (SEMANTICS.md
§1). cvc5 is not installed, so its adapter is deferred to M8.
