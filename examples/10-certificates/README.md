# Example 10: certificates and trust levels

Certificates record exactly what was proved: the queries, bound to the law
and the implementation. Anyone can validate them later, independently.

```sh
cp -R examples/01-basics /tmp/basics && cd /tmp/basics
laws certify                 # writes certs/Basics.<law>.rakucert
laws verify                  # VALID ... trust: cross-checked  (z3 and cvc5 both re-solved every query)
```

Then try to cheat:

```sh
# 1. weaken a law: the certificate no longer matches the proposition
sed -i '' 's/double($x) == $x + $x/double($x) == double($x)/' laws/Basics.rakulaw
laws verify certs/Basics.double-is-addition.rakucert   # REJECTED: not bound to the current proposition

# 2. change the implementation: the certificate is stale
sed -i '' 's/$x \* 2/$x * 2 + 0/' lib/Basics.rakumod
laws verify                                            # REJECTED: a definition it relies on changed

# 3. edit a certificate by hand (even recomputing its digests): its queries
#    are not the ones derived from the sources, or its digest fails
```

The trust levels:
* `solver-trusted`: one solver answered `unsat` to each query.
* `cross-checked`: z3 and cvc5 both did. This is two independent
  implementations, but still not a checked proof.
* `proof-checked`: each query has a cvc5 CPC proof checked by Ethos against
  that exact query. A proof in a format without an available checker makes
  validation fail rather than pass.

See docs/certificates.md and docs/tcb.md.
