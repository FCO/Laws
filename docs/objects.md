# Classes, roles and role laws (Milestone 7)

The verifier analyses a conservative object-oriented subset. Everything
outside it is reported as UNSUPPORTED with the reason; nothing is assumed.
The facts behind each rule are in `experiments/m7/NOTES.md`.

## The subset

```raku
unit module Shapes;

role Shape is export {
    method area(--> Int:D) { ... }
    method double-area(--> Int:D) { 2 * self.area }      # role method: dispatches to the class
}

class Rect does Shape is export {
    has Int:D $.w is required where * >= 0;              # attribute invariants
    has Int:D $.h is required where * >= 0;
    has Int:D $!unit = 1;                                # private: always its default
    method area(--> Int:D) { $!w * $!h }
    method scaled(Int:D $k where * >= 0 --> Rect:D) { Rect.new(:w($!w * $k), :h($!h * $k)) }
}
```

* **Attributes**: scalar, typed (`Int:D`, `UInt:D`, `Bool:D`, `IntList`,
  `BoolList`), with `is required` or a closed default, optional `where`.
  Private attributes need a default; the default constructor never sets them.
* **Mutable attributes** (`is rw` on a public attribute, or on the class):
  only an object built by `C.new(...)` in the same body, held by one `my`
  variable, may be assigned (`$p.a = v`, `op=`, `++`). The assignment is
  the object rebuilt with that attribute replaced, so the attribute's
  type and `where` clause are checked as Raku does. Mutating a parameter,
  `self` (`$!a = v` in a method), or an object that another variable may
  hold (`my $q = $p` before the mutation) is rejected: someone else may
  see the change. See SEMANTICS.md, "Routines".
* **Construction**: only the default constructor `C.new(:a(...), ...)`. The
  following are rejected: classes that define `new`, `BUILD`, `TWEAK` or
  submethods; unknown named arguments (Raku silently ignores them); missing
  required attributes (the call always dies); and positional arguments.
  A value violating an attribute's type or `where` clause is a construction
  failure (`X::TypeCheck::Assignment`), and is reported as such in
  counterexamples.
* **Methods**: positional parameters and a declared return type. The body
  is in the same subset as subroutines, plus `self`, `$!a`, `$.a`,
  `self.m(...)` and `self!m(...)`.
* **Roles**: methods only (no attributes, not parametric). A role body may
  only contain declarations, because it runs when the role is composed, at
  compile time (the pre-screen enforces this). Class methods override role
  methods; conflicts are rejected.
* **Not supported**: inheritance (`is Parent`), object-valued attributes,
  `multi` methods, methods of `Any`/`Mu`, mixins (`but`, run-time `does`).

## Dispatch: the exact class must be known

A parameter `Point:D $p` also admits instances of every subclass, and a
subclass can override any method, accessors included. A call `$p.norm1` on
such a parameter therefore has no known meaning, and the law is
UNSUPPORTED. State the exact class instead:

```raku
law norm-nonnegative(Point:D $p where { .WHAT === Point }) { $p.norm1 >= 0 }
```

Objects built with `C.new` are exactly of class `C`. Beware of
`where *.WHAT === Point`: the `*` is not curried through `.WHAT`, so that
clause rejects *every* value, and the verifier reports it.

## Role laws

A law with a role-typed parameter is verified once for each analysed class
that does the role and is visible to the law unit. Each instance is a
separate result:

```
PROVEN      Shapes::area-nonnegative[Shapes::Rect]
PROVEN      Shapes::area-nonnegative[Shapes::Square]
REFUTED     Shapes::area-nonnegative[Shapes::Strip]
    counterexample: $s = Shapes::Strip.new(:len(-1), :width(2))
```

A role law is a statement about the classes listed. It says nothing about
classes added later or elsewhere; those are verified when they become
visible to the law unit.

## Semantics

An object of an analysed class is the record of its attribute values (an
SMT datatype with one constructor, `Obj.C.new`). Attribute access is a
field selector. Every attribute's type and `where` clause is an invariant
of every object, because Raku checks them on construction and the objects
are immutable. A method is a definition with an explicit `self` parameter
of its exact class. A role method is analysed separately for each class
that composes it.
