# Certificates (`.rakucert`) and trust levels

```
laws certify [Unit] [--law=name]   # write certs/<Unit>.<law>.rakucert
laws verify [file ...]             # validate (all under certs/ by default)
laws verify --format=json          # schema laws-verify/1
```

`laws verify` exits 0 only if every certificate is VALID. It exits 1 if any
is REJECTED, and 2 if there is nothing to validate.

## What a certificate contains (`laws-cert/1`)

| Field | Meaning |
|---|---|
| `identity`, `kind`, `strategy` | the theorem, and how it was established |
| `proposition`, `proposition-digest` | the logical form of the statement (IR) |
| `definitions` | identity → SHA-256 of the IR of each implementation relied on |
| `classes` | class → digest of its object model (M7) |
| `foundation` | version of the semantic foundation (`Laws::Semantics::VERSION`) |
| `obligations` | every obligation of the proof: `id`, `method` (`smt` or `normalization`), the exact SMT-LIB `query`, its digest, the facts it `assumes`, and the answers of the solvers when it was certified |
| `assumes` | theorems and foundation lemmas the queries use as facts |
| `digest` | SHA-256 of all of the above (canonical JSON) |

## Validation

`laws verify` treats a certificate as untrusted input. In order, it:

1. checks the format and the content digest (any edit is detected);
2. **binding**: it recomputes the digests of the proposition, the
   definitions, the classes and the foundation from the *current* sources,
   re-derives the obligations, and requires the identical set of queries.
   Weakening a law, changing the implementation, changing a class, or
   editing a query (even with the digest recomputed) is rejected with the
   reason;
3. re-solves every query in a fresh solver process for each solver
   installed (z3, cvc5), independently of the run that produced it. If any
   solver finds a query satisfiable, the certificate is rejected;
4. validates the certificates of everything listed in `assumes`,
   recursively (lemmas, imported theorems, foundation lemmas). A missing or
   rejected dependency rejects the certificate;
5. rejects any proof object for which no independent checker is installed.
   An unsupported proof format can never produce a successful validation.

## Trust levels

The level of a certificate is the weakest over its queries and dependencies:

| Level | Meaning | Available here |
|---|---|---|
| `solver-trusted` | one solver answered `unsat` to every query | yes |
| `cross-checked` | z3 **and** cvc5, two independent implementations, answered `unsat` to every identical query | yes, with cvc5 installed |
| `proof-checked` | every query has a cvc5 CPC proof without holes or trust steps, checked by Ethos against the CPC signature of the same cvc5 version | **no**: Ethos is not installed. It is reported as unavailable, never assumed |

`cross-checked` is **not** a checked proof. It removes dependence on one
solver's bugs, not on the shared problem statement. Obligations closed by
normalization involve no solver and are listed in the reasons: they belong
to the verifier's trusted code. In every case the rest of the trusted base
remains: the frontend, the semantics, VC generation and the proof
structure. See [tcb.md](tcb.md).

Why CPC and not Alethe/Carcara: cvc5 refuses to produce Alethe proofs for
the queries Laws generates (datatypes, `define-fun-rec`, `div`/`mod`). See
`experiments/m8/NOTES.md`.

Certify without the cache: `laws certify` always poses every query (a
cached result has no queries to record), and `laws verify` re-derives them.

### Which laws reach `proof-checked`

Int, Bool, FatRat and List laws do. Num (floating-point) laws stop at
`cross-checked`: cvc5's floating-point proofs contain `trust` steps (the
bit-blasting of FP operations), so Ethos answers `incomplete`, and
floating-point is only in the "expert" part of the CPC signature, which cvc5
itself excludes from its safe mode. Laws does not count either of those as
a checked proof.

## Certificates as replay hints

`laws check` and `laws verify` use the certificates under `certs/` and
those installed with distributions as hints (D-038). The recorded query of
an obligation is rebuilt from the current sources and solved, here, only
if the texts are identical: this skips the proof search, not the solving.
A hint is not evidence. A modified, stale or forged certificate makes no
difference to the result. The report says how many obligations were
replayed; `--no-hints` turns hints off.
