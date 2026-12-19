# Trust model

See [SECURITY.md](../SECURITY.md) for the full threat model. In short:

* **Trusted** for PROVEN: Rakudo's RakuAST frontend, Laws' extraction,
  the semantic foundation (differentially tested), VC generation, and Z3's
  `unsat` answers. The report's trust level is `solver`.
* **Never trusted**: Z3 models (re-evaluated exactly), cache entries
  (authenticated and re-validated against current sources), proof guidance
  (all steps checked), lemmas (verified).
* **Certificates** (Milestone 8): `laws certify` / `laws verify`. A
  certificate is bound to the proposition, the definitions, the classes and
  the foundation. Validation re-solves every query with z3 and cvc5
  (`cross-checked`). See [certificates.md](certificates.md).
* **Independently checked proofs** (`proof-checked`): every query has a
  cvc5 CPC proof that Ethos checks against that exact query. The solvers
  then leave the trusted base for that query; what remains is Ethos, the
  CPC signature, and the generation of the queries. See
  [tcb.md](tcb.md) for the full audit.
