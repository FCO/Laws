# Law and proof language

## Files and units

| file | declares | contains |
|---|---|---|
| `lib/**.rakumod` | `unit module M;` | the implementation (ordinary Raku) |
| `laws/**.rakulaw`, `resources/laws/**.rakulaw` | `unit laws U;` | laws and lemmas |
| `proofs/**.rakuproof` | `unit proofs U;` | proof guidance and lemmas for unit `U` |

A proof unit is associated with the law unit of the same name. No import
or attribute is needed.

## Imports

In law and proof files, an ordinary `use X;` makes available:

* the exported routines of module `X`, analysed from source and never
  loaded; and
* the exported laws of law unit `X`, as automatically selected facts.

`use Laws;` is not needed, and is reported as redundant.

## Laws and lemmas

```raku
law name(SIGNATURE) [is export] { PROPOSITION }
lemma name(SIGNATURE) [is export] { PROPOSITION }
```

* The signature has positional scalar parameters with the types of
  SEMANTICS.md and optional `where` clauses. These are the premises.
  Types: `Int:D`, `UInt:D`, `Nat:D` (Laws::Types), `Bool:D`, `FatRat:D`,
  `Num:D`; also `Int`, `Int:_`, `Int:U` (and the same for Bool, FatRat,
  Num), which admit a type object, so use `.defined` or `//` before using
  the value (SEMANTICS.md, "Type objects"); `IntList`, `BoolList`, `FatRatList`, `NumList`, `IntArray`,
  `BoolArray` (Laws::Types, as `$xs` parameters); objects of analysed
  classes.
* The body is one Boolean expression, written in Raku with Raku's
  precedence and name resolution. It may be preceded by the statements a
  routine body allows (local bindings, accumulating `for` loops, and
  mutations of local containers and fresh objects; SEMANTICS.md,
  "Routines"). In routines and methods, the result may also be an
  `if`/`elsif`/`else` or a `with`/`else` (D-044). A law with
  statements:

  ```raku
  law push-pop(IntList $xs, Int:D $x) {
      my @a = $xs.List;
      @a.push($x);
      @a.pop;
      @a.List eqv $xs
  }
  ```
* Quantifiers: `exists Int:D $y where … { P }`, `forall Int:D $y { P }`.
* A lemma is verified exactly like a law. "Lemma" marks supporting
  knowledge, and lemmas are verified first.
* `is export` makes the law available to units that import this one.

## Proofs

```raku
proof law-name { STEP; STEP; … }
```

A proof has no signature: it inherits its target's signature. It can
refer to the target's parameters, but cannot change them or add premises.
Nothing after the steps is needed: no `qed`, no `by-smt`. Remaining
obligations are discharged automatically. See
[proof-strategies.md](proof-strategies.md).

Steps:

| step | meaning |
|---|---|
| `induction $n;` | natural-number induction on `$n` (premises must imply `$n >= 0`) |
| `induction $n { base { … } step { … } }` | with separate guidance for each case |
| `using &law, &lemma;` | add established theorems as facts |
| `unfold &f;` | unfold the definition of `f` one more level |
| `rewrite &law;` | rewrite the goal with an established equation (its premises become obligations) |
| `cases C1, C2, …;` | case split; the cases must be exhaustive (checked); later steps apply to each case |
| `have P;` | prove `P`, then assume it |
| `witness E, …;` | prove an `exists` goal by giving the value(s) |
| `contradiction;` | prove that the current hypotheses are contradictory |
| `by-contradiction;` | proof by contradiction: assume the negation of the goal; the goal becomes `False` (later `have` steps derive it) |
| `simplify;` | normalize (no obligations) |

Forbidden: `assume`, `admit`, `sorry`, `axiom`, `trust`, `postulate`.
They are rejected because proofs may not introduce unproved assumptions.
A `law` declared in a proof file, a restated signature, duplicate proofs,
unknown steps, self-use and circular use are all errors.

## What implementations may contain

Laws are about ordinary Raku code. The routines a law calls must stay in
the subset of SEMANTICS.md. Beyond pure expressions, these are interpreted
exactly (M9):

```raku
sub horner(Int:D $x --> Int:D) {
    my $acc = 3;
    $acc = $acc * $x + 2;      # reassignment: a new binding
    $acc *= $x; $acc++;        # op= and ++ (Int)
    $acc
}

sub count-big(IntList $xs, Int:D $t --> Int:D) {
    my $n = 0;
    for $xs.List -> $x { $n++ if $x > $t }   # one accumulator: a fold
    $n
}
```

The following are rejected, with a reason:
* a reassigned variable used inside a closure;
* `for $xs` (it iterates once, over the item);
* loops updating two variables;
* `while`, `next` and `last`;
* statement modifiers anywhere except on these assignments.
