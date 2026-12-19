# Milestone 7 feasibility: object-oriented verification

Run with `raku experiments/m7/NN-*.raku` (Rakudo v2026.09-198).

## Raku semantics observed (01)

| Observation | Consequence |
|---|---|
| A subclass can override **any** method, accessors included (`class Liar is Point { method x { 42 } }`), and an instance of it binds to `Point:D`. | A method call on a value typed `Point:D` is dynamically dispatched to an unknown class. Such calls are only analysed when the receiver's class is known **exactly**. |
| `where { .WHAT === Point }` rejects subclass instances; `where *.WHAT === Point` does **not** work (`*.WHAT` is not curried: it is the `.WHAT` of `Whatever`, so the constraint rejects everything). | Exactness of a parameter is written `Point:D $p where { .WHAT === Point }`; the curried form is reported as a mistake. |
| The default `new` takes only named arguments; a missing `is required` attribute dies (X::Attribute::Required); a value failing the attribute type or `where` dies (X::TypeCheck::Assignment); **unknown named arguments are silently ignored**; `has Int:D $.x` accepts `True`. | `C.new(...)` is modelled as record construction with obligations for every attribute constraint; unknown named arguments are rejected as almost certainly a mistake; a class with its own `new`/`BUILD`/`TWEAK` is not supported. |
| Public accessors are read-only (`$p.x = 5` dies); attributes change only through `is rw` or assignment inside methods (`$!n++`). Attribute constraints are container constraints: they hold even after assignment. | A class is accepted only if it is immutable: no `is rw` (attribute or class), and no method assigns to an attribute. Attribute types and `where` clauses are then invariants of every object. |
| A role's stub method (`...`) must be implemented by the composing class (compile-time error otherwise); a role's concrete methods are composed into the class and dispatch through `self`. | Method resolution for an exact class: the class's own methods, then the methods composed from its roles, then its (analysed) parent classes. |
| Private methods are not virtual (`self!priv` in `Base` calls `Base!priv` even on a `Derived` instance). | `self!m` resolves statically to the class that declares the calling method. |
| `eqv` on objects of the same class compares attribute values (and `(True) eqv (1)` is False); `===` is identity. | Neither is interpreted: object equality is not part of the subset. |

## RakuAST shapes (02, 03)

* `RakuAST::Class` / `RakuAST::Role` (`.declarator`), body statements under `.body.body.statement-list`
  (roles also contain compiler-generated `Role::ResolveInstantiations` / `Nqp` statements).
* Attributes: `RakuAST::VarDeclaration::Simple` with `scope eq 'has'`, `twigil` `.`/`!`, `.type`,
  `.traits` (`Trait::Is required` / `rw`), `.initializer`, `.where`.
* Methods: `RakuAST::Method` (`.private`), body statements as for subs. `$!x` is `Var::Attribute`,
  `$.x` is `Var::Attribute::Public` (a method call on `self`), `self` is `Term::Self`,
  `self!m` is `Call::PrivateMethod`, `self.m` / `$p.m` is `ApplyPostfix` + `Call::Method`.
* `Point.new(:x(1))`: `ApplyPostfix` whose operand is a `Type::Simple` resolving to the class,
  named arguments are `ColonPair::Value` (or `ColonPair::Variable` for `:$x`).
* The compiled class object (`compile-time-value`) is available after `.AST`; its `^attributes`,
  `^roles`, `^mro` agree with the AST and are used to cross-check the analysis.

## Decisions

* Objects of an analysed class are encoded as an SMT datatype with one constructor whose fields are
  the attributes; accessors are selectors.
* Methods become definitions `Module::Class.method` with an explicit `self` parameter of the exact
  class; inherited and role methods are re-analysed for each concrete class (dispatch on `self`
  depends on it).
* Role laws (a law with a parameter typed by a role) are verified once per analysed concrete class
  doing the role, each instance reported separately; the domain statement says which classes
  are covered (objects of other classes are not).
