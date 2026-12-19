# Example 9: a theorem library shared between distributions

`Parity/` is a distribution that publishes laws (`provides-laws` in
META6.json). `App/` depends on it. Once Parity is installed, `laws check`
in App finds Parity's code and laws through the installed distribution,
re-verifies the imported laws against the installed implementation, and
uses them.

```sh
# install Parity into a private repository (or simply: zef install ./Parity)
zef install --/test --to=inst#/tmp/laws-repo ./Parity
RAKULIB=inst#/tmp/laws-repo laws check --root=App
```

Without the installation, App does not verify: Parity's module and laws
cannot be found. Exported laws are never trusted on the importer's behalf.
They are established again, or reported as stale (docs/distribution.md).
