# Continuous integration

`laws check` is designed to run unattended:

| Exit code | Meaning |
|---|---|
| 0 | `PASS`: every discovered law and lemma is PROVEN and there are no project errors |
| 1 | `FAIL` (some law is REFUTED, UNKNOWN, UNSUPPORTED, TIMEOUT, VACUOUS or CANCELLED) or `ERROR` (project errors: unresolvable imports, protected-law violations, invalid proofs, …) |
| 2 | `NO-LAWS`: nothing to verify (verification cannot succeed without specifications) |

The JSON report's `status` distinguishes `FAIL` from `ERROR`.

`--format json` prints a report with the versioned schema `laws-report/1` (see `docs/cli.md`):
the overall `status`, a `summary` by state, every result with its obligations, dependencies,
counterexample and diagnostics, the solver identity and the trust summary. Consumers must check
`schema` before reading the rest.

A complete GitHub Actions workflow is in [`ci/github-actions.yml`](../ci/github-actions.yml). Its
important properties:

* **Dependencies are installed with zef.** Law libraries published by dependencies (META6
  `provides-laws`) are found in the installed distributions; their theorems are re-verified, never
  taken from evidence (see `docs/distribution.md`).
* **A fresh cache secret per run** (`LAWS_CACHE_SECRET`): cache entries written by a previous run,
  or planted in the repository, fail authentication and are re-verified.
* **The protection key is withheld.** `laws.lock` is compared with the reviewed copy on the target
  branch; a change to it requires human review. A job that held the key could re-protect weakened
  laws (SECURITY.md, T5).
* **Sandboxing.** Counterexample reproduction runs the implementation under `bwrap` on Linux and
  `sandbox-exec` on macOS. When neither is available, reproduction is reported as *not attempted*;
  verification itself never runs project code beyond compile-time analysis (SECURITY.md, T1).
