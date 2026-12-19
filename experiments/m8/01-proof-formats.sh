#!/bin/sh
# Q: which proof formats do the available solvers produce, and are they
#    complete (no unjustified steps)?
Q='(set-option :produce-proofs true)
(set-logic QF_LIA)
(declare-const x Int)
(assert (> x 2))
(assert (< x 1))
(check-sat)
(get-proof)
'
echo "== z3 $(z3 --version)"
printf '%s' "$Q" | z3 -in -smt2 | head -5
echo "   (z3's native proof format has no independent checker available here)"
echo "== cvc5 $(cvc5 --version | head -1)"
for g in rewrite theory-rewrite dsl-rewrite; do
  out=$(printf '%s' "$Q" | cvc5 --lang smt2 --proof-format-mode=alethe --proof-granularity=$g)
  echo "   alethe granularity=$g: steps=$(echo "$out" | grep -c '(step') holes=$(echo "$out" | grep -c ':rule hole')"
done
for fmt in lfsc cpc; do
  out=$(printf '%s' "$Q" | cvc5 --lang smt2 --proof-format-mode=$fmt 2>&1)
  echo "   $fmt: $(echo "$out" | wc -l | tr -d ' ') lines, holes/trust=$(echo "$out" | grep -ci 'trust\|hole')"
done
