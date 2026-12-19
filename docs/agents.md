# Using Laws from coding agents and tools

## Interfaces

* **CLI with JSON.** `laws check --format=json` (`laws-report/1`),
  `laws list --format=json` (`laws-list/1`), `laws verify --format=json`
  (`laws-verify/1`). Exit codes: 0 when everything is established, 1 when
  something is not, 2 when there is nothing to check (docs/ci.md).
* **Raku API** (`Laws::API`). It returns the same documents as plain data:

```raku
use Laws::API;
my %report = check('path/to/project', :law<my-law>);   # laws-report/1
for todo(%report) -> %t {          # what is not PROVEN, and why
    say %t<identity>, ': ', %t<status>;
    say '  counterexample: ', %t<counterexample><values> if %t<counterexample>;
    say '  ', .<message>, (.<requires> ?? " (needs: {.<requires>})" !! '') for %t<diagnostics>.list;
}
my %laws  = theorems('path/to/project');                # laws-list/1
my %certs = verify-certificates('path/to/project');     # laws-verify/1
```

## What an agent can and cannot do

The verifier assumes an agent may try to satisfy verification by changing
the verification environment instead of the code. Therefore:

* A REFUTED result comes with a counterexample that has been reproduced
  against the real implementation. Fix the code, or, if the law is wrong
  and the person who owns the specification agrees, the law.
* Protected laws (`laws protect` writes `laws.lock`) cannot be weakened
  silently. A changed or removed protected law makes `laws check` fail
  until a human re-runs `laws protect`. `Laws::API` has **no** function to
  update the lock, clear the cache, or relax the policy, on purpose.
* There is no `assume`, `admit` or `sorry`. Proof guidance (`.rakuproof`)
  can only narrow the search: every step is checked. Lemmas are proved
  before use.
* Cached results and imported evidence are authenticated and re-validated.
  Certificates are re-derived from the sources and re-solved.
* UNSUPPORTED is not failure-to-try. The diagnostic names the construct
  and the capability needed. Rewriting the code into the supported subset
  (SEMANTICS.md) is legitimate. Deleting the law is not.
