# Milestone 8 feasibility: independent evidence

Available here: z3 5.1.0 (Homebrew), cvc5 1.5.0 (official release binary,
`~/.local/bin/cvc5`). Run `sh experiments/m8/01-proof-formats.sh`; the
`.smt2` files are representative Laws queries.

## Findings

| Question | Finding | Consequence |
|---|---|---|
| Does cvc5 work as a persistent incremental SMT-LIB session? | Yes: `cvc5 --lang=smt2 --incremental` answers every command on a pipe, `print-success`, `push`/`pop`, `get-value`. | The cvc5 adapter shares the process protocol of the Z3 adapter. |
| z3 proofs | z3 emits its native proof terms. There is no independent checker for them here. | z3 results are *solver-trusted*. |
| cvc5 Alethe proofs | With the default granularity, the proof of a trivial QF_LIA query contains 9 `hole` steps ("untranslated rewrite"), which are unjustified. With `--proof-granularity=dsl-rewrite` it has 0 holes. | A proof containing any `hole` (or trust) step is never accepted as a certificate. |
| Alethe on Laws queries | Refused by cvc5: "Proof unsupported by Alethe: contains operator DUMMY_SKOLEM" (datatypes + `define-fun-rec`), and "contains Skolem (kind int_div_by_zero)" (`div`/`mod`). | Alethe, and so Carcara, cannot certify the queries Laws actually produces. |
| cvc5 CPC proofs | CPC (cvc5's Eunoia-based format) expresses both queries with no trust steps: 126 and 275 lines. | CPC checked by **Ethos** (cvc5/ethos, a separate checker program) is the only route to independently checked certificates for these queries. |

## Trust levels (design)

1. `solver-trusted`: one solver answered `unsat`. This is the current behaviour.
2. `cross-checked`: z3 and cvc5 both answered `unsat` to the identical
   SMT-LIB query. Two independent implementations of the same semantics
   agree. This is stronger, but it is still not a checked proof.
3. `proof-checked`: cvc5 produced a CPC proof without holes or trust steps,
   and Ethos checked it against the CPC signature of that same cvc5 version.
   The trusted base is then Ethos, the signature, and the Laws lowering
   (the foundation semantics, the IR and SMT-LIB generation), not the solvers.

A certificate (`.rakucert`) binds the proposition (the digest of its logical
form), the definitions (the digests of their IR), the foundation version and
the exact SMT-LIB queries. Validation re-derives the queries from the current
sources: any change to the law or the implementation invalidates it. A
modified certificate fails its digest or proof check. A proof format with
no available checker never validates.

## Not available without installing more software

* Ethos (binary release `ethos-macOS-arm64.zip`) and the CPC signature files
  (`proofs/eo/cpc` in the cvc5 1.5.0 source tree). Without them, `proof-checked`
  is reported as unavailable, never assumed.
* Carcara (Alethe checker; built from source with cargo). It is of limited
  use given the Alethe limitations above.
