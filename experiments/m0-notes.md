# Milestone 0 Notes (feasibility)

## Environment
- Rakudo: 2026.09-198-g50379ea28a (Raku v6.d, MoarVM 2026.09-38-g597c5351b)
- Z3: available at /opt/homebrew/bin/z3
- cvc5: not found on PATH
- zef/prove6: available

## RakuAST (actual API)
- Use `use experimental :rakuast;` and `"source".AST` to parse source into `RakuAST::StatementList`.
- `nqp::getcomp('Raku').parse(...)` requires compiler-internal args (language_revision etc.); direct `.AST` is the usable high-level entrypoint on this Rakudo.
- Walking works by inspecting node types: `RakuAST::Statement::Expression`, `RakuAST::Sub`, `RakuAST::Blockoid`, `RakuAST::ApplyInfix`, `RakuAST::Ternary`, `RakuAST::Call::Name`, `RakuAST::Var::Lexical`.
- `node.DEPARSE` gives source form; `node.origin` provides source locations (line/column/file when available).
- Signature/body extraction: `$sub.name`, `$sub.signature.DEPARSE`, `$sub.body.statement-list.statements`.

## Slang / custom syntax
- Not implemented in M0. The spec requires `.rakulaw`/`.rakuproof` parsing; feasible path is custom grammar/parser layer or Raku slang hooks. Needs careful isolation (compile-time execution risk). Deferred to M2/M4 with explicit non-executing parsing strategy.

## Z3 integration
- `Proc::Async.new('z3','-in','-smt2', :w)` works for persistent SMT-LIB sessions.
- stdout can be tapped and line-buffered via Channel; supports check-sat/get-model/exit.

## Distribution resources
- Need to confirm zef installs arbitrary `laws/`/`proofs/` dirs; likely safest to also register as resources/manifest. To be validated in M6.

## Risks / limitations discovered
- RakuAST is experimental and API surface is version-sensitive; adapter layer required.
- `.AST` parses Raku code; custom law/proof declarators will not parse as-is without grammar extension. M2 will need a frontend strategy (likely a dedicated parser for law/proof DSL that emits IR, plus RakuAST for .rakumod analysis).
- cvc5 absent locally; M8 blocked until installed.
