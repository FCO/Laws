# Distribution (Milestone 6)

## Publishing a theorem library

Laws ship with an ordinary Raku distribution. zef installs only
`resources/` (D-004), so put the law and proof files there and name them in
META6:

```json
{
  "name": "Geo", "version": "0.1.0", "auth": "zef:you",
  "provides": { "Geo": "lib/Geo.rakumod" },
  "resources": [ "laws/Geo.rakulaw", "proofs/Geo.rakuproof", "laws/EVIDENCE.json" ],
  "provides-laws":   { "Geo": "resources/laws/Geo.rakulaw" },
  "provides-proofs": { "Geo": "resources/proofs/Geo.rakuproof" },
  "laws-evidence": "resources/laws/EVIDENCE.json"
}
```

Laws marked `is export` can be used by other units that `use Geo;`.
`laws evidence` writes the evidence file: for every exported, established
theorem it records the theorem's identity and status, and a digest of its
logical form, of every definition it relies on (their IR), of the object
models of the classes involved, and of the foundation version.

## Using installed libraries

`laws check` resolves `use X;` in law files against the project first, then
against the installed distributions (`$*REPO`, for example
`RAKULIB=inst#/path` or a zef installation). The library's law units and the
implementation modules it verifies come from the installed copies
(`Distribution.content`). The verifier never loads or runs them: they are
analysed exactly like project sources.

* **Imported theorems are re-verified, never trusted.** They are verified as
  far as the project relies on them, and their results are cached like any
  other. Evidence is a cross-check, never a proof.
* **Stale evidence is rejected.** When the published evidence for a
  theorem does not match the installed sources (the implementation changed,
  the law changed, a class changed, or another foundation version is in
  use), `laws check` reports `stale-evidence` and verifies the theorem
  locally. Malformed or unknown-format evidence is reported the same way.
* **Protected specifications cover imported laws.** `laws protect` records
  every law the project can see, including those of installed libraries. If
  a later installation provides a weakened version of a protected law,
  `laws check` fails with `protected-law` (see `t/laws/90-distributions.rakutest`).

## Verification dependencies

A unit's imports are its verification dependencies. A missing module or
law unit is an error at the `use` statement, and the unit's laws are not
verified. Cycles are reported.

## CI

See [ci.md](ci.md) and [`ci/github-actions.yml`](../ci/github-actions.yml).
