# `laws` command line

All commands take `--root=DIR` (default `.`).

| command | |
|---|---|
| `laws check [UNIT] [--law=NAME]` | verify all laws, one unit's laws, or one law |
| &nbsp;&nbsp;`--format=json` | machine-readable report (schema `laws-report/1`) |
| &nbsp;&nbsp;`--timeout=SECONDS` | per-query solver timeout (default 10) |
| &nbsp;&nbsp;`--no-reproduce` | do not reproduce counterexamples in the sandbox |
| &nbsp;&nbsp;`--no-cache` | ignore and do not write the cache |
| &nbsp;&nbsp;`--no-lean` | ignore `proofs/*.lean` (accept only solver-trusted results; docs/lean.md) |
| &nbsp;&nbsp;`--isolated` | run the whole verification under the OS sandbox (no network, no writes outside a private directory; no cache, no reproduction; SECURITY.md T1) |
| `laws certify [UNIT] [--law=NAME]` | write `.rakucert` certificates under `certs/` (docs/certificates.md) |
| `laws verify [FILE…] [--format=json]` | validate certificates against the current sources (schema `laws-verify/1`) |
| `laws evidence [--output=FILE]` | write EVIDENCE.json for exported, established theorems (docs/distribution.md) |
| `laws list [--format=json]` | discovered laws and lemmas |
| `laws search TEXT` | laws whose name or statement contains TEXT |
| `laws explain LAW` | logical form, status, obligations with their strategies, facts used (always re-verified) |
| `laws graph LAW` | theorems and definitions it depends on, with statuses |
| `laws dump-ir LAW` | the theorem's IR and the IR of the definitions it uses |
| `laws dump-smt LAW` | the SMT-LIB queries issued for each obligation |
| `laws export-lean LAW [--check] [--output=FILE]` | the law and its definitions in Lean 4; `--check` has Lean check them and try its automation (docs/lean.md). Never changes a law's status |
| `laws protect` | record the current laws in `laws.lock` (see SECURITY.md) |
| `laws cache clear` | remove cached results |
| `laws watch [--interval=1]` | re-run `check` when `.rakumod`, `.rakulaw` or `.rakuproof` files change |

Exit status of `check`: `0` when every discovered law and lemma is PROVEN
and there are no project errors (strict policy); `1` otherwise; `2` when
no laws were found.

## JSON report (`laws-report/1`)

```json
{
  "schema": "laws-report/1",
  "status": "PASS | FAIL | ERROR | NO-LAWS",
  "verifier": {"name": "laws", "version": "0.1.0"},
  "policy": {"name": "strict", "required": "…"},
  "backend": {"name": "z3", "identity": "z3 5.1.0", "interface": "…"},
  "trust": {"level": "solver-trusted", "foundation": "laws-foundation-0.1.0", "rakudo": "…", "independent-check": false},
  "limits": {"timeout": 10, "unfold-depth": 3, "...": "..."},
  "summary": {"total": 4, "PROVEN": 4, "REFUTED": 0, "UNKNOWN": 0, "UNSUPPORTED": 0,
              "TIMEOUT": 0, "VACUOUS": 0, "ERROR": 0, "CANCELLED": 0},
  "results": [
    {"identity": "Example::sum-formula", "kind": "law", "status": "PROVEN",
     "strategy": "induction on $n", "trust": "solver", "cached": false, "exported": false,
     "location": {"file": "laws/Example.rakulaw", "line": 20, "column": 5},
     "obligations": [{"kind": "termination", "status": "PROVEN", "description": "…", "time": 0.01}],
     "unresolved": [],
     "counterexample": {"values": {"x": 0}, "evaluated": "False", "confirmed": true,
                        "reproduction": "confirmed against implementation (sandbox-exec sandbox): …"},
     "diagnostics": [{"severity": "error", "code": "…", "message": "…", "location": {}}],
     "dependencies": {"definitions": ["Example::sum-to"], "theorems": []},
     "time": 0.12}
  ],
  "diagnostics": [],
  "time": 1.3
}
```

Additive changes keep the schema name. Incompatible changes change it.
