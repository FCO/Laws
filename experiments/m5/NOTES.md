# Milestone 5 feasibility: finite immutable collections

All experiments are executable (`raku experiments/m5/NN-*.raku`, `z3 experiments/m5/NN-*.smt2`)
and were run against Rakudo v2026.09-198 and Z3 5.1.0.

## Raku semantics observed (01, 04, 06, 07, 09)

| Observation | Consequence for the verifier |
|---|---|
| `Int:D @xs` accepts lazy typed arrays (`my Int:D @l = lazy 1..*`), arrays with holes (holes read back as the type object `Int:D`) and even `Array[Int]` (no `:D` on elements). It rejects a plain `List`. | `Int:D @xs` does **not** denote "finite list of defined Ints". It is not accepted as a collection domain. |
| `@xs` parameters bind Arrays, which the callee can mutate (`@x.push` is visible to the caller). | Only pure methods are interpreted; mutators are rejected. |
| `List eqv Array` is `False`; `Seq eqv List` is `False`; `(True,) eqv (1,)` is `False`. | `eqv` depends on the exact container and element types. The domain must fix them: **exactly `List`, elements exactly `Int`** (no `Bool`, `IntStr` or other subclasses). |
| `.reverse`, `.map`, `.grep` return a `Seq`; `.List` converts. `(|a, |b)` and `(x, |a)` are `List`s; `$xs[1..*]` is an eager `List`. | IR distinguishes `List[E]` and `Seq[E]`; both lower to the same SMT datatype, but `eqv` between them is `False`, and a `Seq` returned where `IntList` is declared fails the return check. |
| A `Seq` can be iterated once (`X::Seq::Consumed` on a second `.map`). | Seq values are only used immediately (receiver of a method, operand of `eqv`/`[+]`, result); they cannot be bound to a variable. |
| `$xs[$i]` past the end yields `Any` (`Any + 1` is `1` with a warning); a negative index is an `X::OutOfRange` Failure. | Indexing has the precondition `0 <= i < elems`, proved at every use. |
| `$xs[-1..*]` dies with X::OutOfRange; `$xs[k..*]` for `k >= elems` is `()`. | `$xs[k..*]` = drop k, precondition `k >= 0`. |
| `.reduce(-> $a, $b {...})` (and `.reduce(* + *)`) **dies on 0 and on 1 element** ("Too few positionals"); `[+] ()` is 0, `[*] ()` is 1. | `reduce` with a 2-ary lambda has precondition `elems >= 2`; `[+]`/`.sum` and `[*]` are total. |
| `.grep` uses the truthiness of the block result. | Only Bool-valued predicates are accepted (Int truthiness is not modelled). |
| `.elems` of a lazy list throws `X::Cannot::Lazy`; some operations on lazy lists never terminate. | Lazy values are outside the domain: ranges with `*`/`Inf` (except the `k..*` slice index), `lazy`, `...`, `gather` are rejected. |
| `List.^find_method(...)` for every interpreted method lives in `SETTING::src/core.c/…`; `augment` cannot redefine an existing method (and is rejected by the pre-screen anyway). | The verifier checks method provenance at run time (defence in depth against `.^add_method`-style patching in dependencies). |

### Domain decision

Collection parameters use the trusted subset types exported by `Laws::Types`:

```raku
subset IntList  of List where { is-int-list($_) };   # exactly List, eager, every element .WHAT === Int, defined
subset BoolList of List where { is-bool-list($_) };
```

The subset check is ordinary Raku code that Rakudo runs on binding, so the premise is enforced by the
language itself. It is part of the TCB and is covered by differential tests.

## Solver encoding (02, 03, 08)

* Z3's built-in sequence theory proves length facts (`seq.len (seq.++ a b)`), but returns `unknown`
  for anything needing induction (`foldl` over `seq.++`, length of a recursive reverse), and took ~20 s.
* An algebraic datatype `List.E = nil | cons(hd: E, tl: List.E)` with `define-fun-rec` definitions of
  `elems`, `append`, `reverse`, `sum`, … discharged every induction step and the palindrome law (with
  facts) in under 0.1 s, and produces readable counterexamples (`(cons 46 (cons 47 nil))`).
* Laws cannot quantify over functions (a Raku `&f` parameter admits effectful and partial code), so
  every lambda in a goal is concrete. Lambdas are **defunctionalized**: each distinct `map`/`grep`/`reduce`
  lambda becomes its own `define-fun-rec` over the list, with captured variables as extra parameters.
  Everything stays first-order (SMT-LIB 2.6, portable to cvc5).

Decision: ADT + `define-fun-rec` foundation functions + defunctionalized lambdas; structural induction
(base `nil`, step `cons(h, t)` with the hypothesis for `t`) is performed by the verifier.
