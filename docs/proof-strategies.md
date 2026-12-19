# Proof strategies

## What happens automatically

For each law, in order:

1. **Premises satisfiable?** If not, the law is VACUOUS.
2. **Safety obligations**, one for each partial operation and call
   reachable in the law, under its path condition (short-circuit and
   conditional branches are respected).
3. **Admissibility** of every recursive definition used: failure-freedom
   of the body, return constraints, and termination by a parameter that is
   `>= 0` and strictly decreasing at each recursive call.
4. **Main goal**: normalization and inlining of non-recursive definitions,
   selected facts, and ground unfolding of recursive definitions (depth
   `unfold-depth`, at most `max-unfold-terms` instances). The SMT query
   asks whether the negated goal is satisfiable.
5. **Automatic induction.** If the main goal fails, no proof is given, and
   a recursive definition is involved, natural-number induction is tried
   on each non-negative integer parameter.

Facts are selected deterministically: established exported theorems of
imported units, and earlier theorems of the same unit (lemmas first). Of
those, the ones sharing symbols with the goal are used, at most
`max-theorems` per query. The unsat core records which facts a proof
actually used (see `laws explain`).

## When to add guidance

| symptom (`laws explain`) | try |
|---|---|
| main goal UNKNOWN with a recursive function | `induction $n;` |
| the step case needs a known property | `using &that-law;`, or state it as a `lemma` |
| a needed property is not obvious | `have P;` (it becomes its own obligation) |
| different behaviour in different regions | `cases $x > 0, $x < 0, $x == 0;` |
| an existential | `witness $x div 2;` |
| definitions need deeper unfolding | `unfold &f;` |
| non-linear arithmetic | a lemma isolating the non-linear fact |

Guidance is never trusted. Every step produces obligations, and a wrong
step leaves the law UNKNOWN with a diagnostic, for example "this
obligation fails at `$x = 0`, but the law itself does not: the proof step
is at fault".
