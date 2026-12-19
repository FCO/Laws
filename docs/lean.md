# Lean 4 export

`laws export-lean LAW` writes a law, and every definition it depends on,
as a Lean 4 file. `--check` also has Lean check that file and try to prove
the law with Lean's own automation. `--output=FILE` writes the file instead
of printing it.

```
$ laws export-lean Stats::doubled-total --root=examples/06-lists --check
Stats::doubled-total: LEAN-PROVED -- proved by Lean automation; axioms: propext, Classical.choice, Quot.sound
```

The export is **not** part of Laws' trusted verification path. Nothing
`export-lean` says changes a law's status: a law that Lean proves and Laws does not
stays UNKNOWN, and a PROVEN law stays PROVEN whatever Lean says. The
export is for people who want an independent check in a proof assistant,
or want to finish a proof there. See D-039. To have a proof written in
Lean count, put it in `proofs/*.lean`. See the last section.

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

## Proofs written in Lean (`proofs/*.lean`)

When the solver cannot prove a law, you can prove it in Lean. Laws writes
the statements, and you write only the proofs. Files in `proofs/` with the
extension `.lean` are used by `laws check`. Lean is needed only when such
files exist.

```lean
import LawsSpec

theorem rev_acc_gen : ∀ (xs acc : List Int), «Tri::rev-acc» xs acc = xs.reverse ++ acc := by
  intro xs
  induction xs with
  | nil => intro acc; unfold «Tri::rev-acc»; simp
  | cons h t ih => intro acc; unfold «Tri::rev-acc»; simp [Laws.drop, Laws.at, ih]; intro hc; omega

theorem «Tri::rev-acc-reverse» : «Tri::rev-acc-reverse».statement := by
  intro xs; simp [rev_acc_gen]

-- a proof from another law: that law must be PROVEN (no cycles)
theorem «Tri::rev-acc-twice» (h : «Tri::rev-acc-reverse».statement) : «Tri::rev-acc-twice».statement := by
  intro xs; rw [h, h]; simp
```

```
PROVEN      Tri::rev-acc-reverse   lean: theorem Tri::rev-acc-reverse in proofs/Tri.lean
...
Lean: 2 established laws rest on Lean proofs (proofs/*.lean), trusting the Lean kernel and Laws::Lean's translation of laws into Lean statements.
```

`LawsSpec` is generated from the project. It contains the prelude, every
definition that the laws use, and `«law».statement` for each law that
can be exported. `laws export-lean LAW` prints the same text for one law.
A theorem proves law X when its type is exactly `«X».statement`, or
`«A».statement → … → «X».statement`. Auxiliary lemmas can have any
name and type.

How a proof is checked:

1. `LawsSpec` is compiled. Declarations that Lean cannot elaborate are
   dropped together with the laws that use them.
2. Your file is compiled against `LawsSpec` under the OS sandbox (no
   network, writes only to a fresh directory, only the Lean toolchain may
   run). Compiling runs your tactics and meta-programs, which is why the
   sandbox is used. Without an OS sandbox, proofs are not compiled.
3. A checker program that is part of Laws reads both compiled modules. It
   refuses imports other than Init, Std, Lean and LawsSpec, and it refuses
   any redeclaration. It **replays every declaration through the Lean
   kernel**, so `set_option debug.skipKernelTC`, `addDecl` from
   meta-code, or a forged `.olean` cannot introduce an unchecked theorem.
   It matches theorem types against the statement constants, and it
   accepts only the standard axioms (propext, Classical.choice,
   Quot.sound). `sorry` and your own `axiom`s are rejected.

**Trust.** A law proved this way is PROVEN with trust `lean`. Its
dependents are PROVEN with trust `solver+lean`. Such a result rests on
three things:

* the Lean kernel;
* Laws::Lean's translation of the law into a Lean statement. The
  translation is differentially tested against Raku (t/laws/9a-lean),
  but not verified;
* Lean's reader for the `.olean` files compiled in the sandbox.

These results are reported separately, not cached, and not certified
(certificates hold SMT queries). `laws check --no-lean` ignores
`proofs/*.lean`, for a policy of solver trust only. If the solver
confirms a counterexample of a law that a Lean theorem proves, the law is
ERROR: the translation or the foundation is wrong. See D-043 and
`t/laws/9c-lean-proofs.rakutest`.
