# Lean 4 export

`laws export-lean LAW` writes a law, and every definition it depends on,
as a Lean 4 file. `--check` also has Lean check that file and try to prove
the law with Lean's own automation. `--output=FILE` writes the file instead
of printing it.

```
$ laws export-lean Stats::doubled-total --root=examples/06-lists --check
Stats::doubled-total: LEAN-PROVED -- proved by Lean automation; axioms: propext, Classical.choice, Quot.sound
```

Lean is **not** part of Laws' trusted verification path. Nothing Lean
says changes a law's status: a law that Lean proves and Laws does not
stays UNKNOWN, and a PROVEN law stays PROVEN whatever Lean says. The
export is for people who want an independent check in a proof assistant,
or want to finish a proof there. See D-039.

## What is exported

| Raku / Laws | Lean 4 |
|---|---|
| `Int`, `Bool` | `Int`, `Bool` |
| `IntList`, `BoolList`, `Seq`, read-only `IntArray`/`BoolArray` | `List Int`, `List Bool` |
| `+ - *`, unary `-`, `abs`, `max`, `min`, comparisons | the same operations on `Int` |
| `div`, `mod` / `%` (floor: the remainder has the divisor's sign) | `Int.fdiv`, `Int.fmod`. **Not** Lean's `/` and `%`, which are Euclidean |
| `%%` | `a % b = 0` (equivalent for `b ≠ 0`, which must be proved) |
| `&&`, `\|\|`, `!`, Bool `==` | `∧`, `∨`, `¬`, `=` (in propositions); `decide` gives the Bool |
| `.elems`, `(\|a, \|b)`, `.reverse`, `[i]`, `[k..*]` | `length`, `++`, `List.reverse`, `xs[i.toNat]`, `List.drop k.toNat` (with proofs, below) |
| `.sum`, `[*]` | right folds of `+` and `*` |
| `.map`, `.grep`, a `for` loop updating an accumulator, `.reduce` | `List.map`, `List.filter`, `List.foldl`, `List.foldl` from the head |
| a definition | a `def` with a typed parameter for each Raku parameter, and a proof parameter for each of its premises (`UInt`, `where`) |
| a call | the arguments plus a proof of each premise, by `omega` (or `simp_all`/`decide`) |
| a recursive definition | `termination_by` the measure Laws found (`n.toNat`, `xs.length` or a pair of them). **Lean checks the decrease itself** |
| a law | `def «Unit::law».statement : Prop`: `∀` the parameters, their premises (as named hypotheses) imply the conclusion |

Everything else (strings, hashes, FatRat, Num, objects, definitions
that call each other) is refused with the reason, never approximated.

The translation is differentially tested against Raku
(`t/laws/9a-lean.rakutest`). Every exported primitive is applied to random
values, negative divisors included. Lean's result (`#eval`) must equal the
result of Raku's own operator. Exported recursive definitions are compared
the same way, against the IR evaluator.

## Results of `--check`

| status | meaning |
|---|---|
| `LEAN-PROVED` | Lean accepted the definitions and the statement, its automation proved the statement, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` |
| `STATED` | Lean accepted the definitions (with their termination) and the statement; its automation did not find a proof. The file contains the statement and no theorem |
| `REJECTED` | Lean rejected the file (for example, a call premise `omega` could not prove), or a proof used another axiom |
| `UNSUPPORTED` | the law uses something outside the exported fragment |
| `NO-LEAN` | `lean` is not installed (the file is still produced) |

The automation tried is fixed: `omega`, `simp_all` (unfolding the
exported definitions, and rewriting `Int.fdiv`/`Int.fmod` to Euclidean
division so that `omega` understands it), and structural induction on
each list parameter. The exporter never writes `sorry`, `admit` or
`axiom`, so a `STATED` file has a statement to prove and nothing claimed.

## Failures and return constraints

In Lean every function is total: `Int.fdiv x 0` is `0`, and `xs[i]!` is a
default outside the list. Raku fails there instead. So that Lean does not
silently accept a law Raku can break, the operations that can fail take a
proof that they are used inside their domain:

| operation | Lean (prelude of every exported file) | proof required |
|---|---|---|
| `div`, `mod`, `%%` | `Laws.div`, `Laws.mod`, `Laws.divisible` | the divisor is not 0 |
| `xs[i]` | `Laws.at` | `0 ≤ i < xs.elems` |
| `xs[k..*]` | `Laws.drop` | `k ≥ 0` |
| `.reduce` | `Laws.reduce` | at least two elements |
| a call of a definition with premises (`UInt`, `where`) | its proof arguments | each premise |

Each proof is found by `omega` (or `simp_all`, `decide`), with the
enclosing conditions and premises as named hypotheses. If one cannot be
found, Lean rejects the file: `REJECTED`, as for
`Buggy::ratio-defined`, where `$b` may be 0.

A return constraint (`--> UInt:D`) makes Raku die when it is violated. It
becomes `«f».returns`, a conjunct of the statement, so a law over a
routine that breaks its own return type cannot be Lean-proved
(`Buggy::to-natural-pred`).

Two limits remain. A proof that needs more than `omega` and the
hypotheses at hand gives `REJECTED` for a law that may well be safe. And
return constraints are not available as facts inside the statement, so a
premise that depends on another routine's return type is not proved.

## Installing Lean

The export works without Lean. `--check` needs `lean` on `PATH` (or in
`~/.elan/bin`). The test suite skips the Lean checks when it is missing.
CI uses Lean 4.37.1, installed with elan.
