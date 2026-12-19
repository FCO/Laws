# Examples

* `examples/01-…` to `examples/10-…`: graded examples, from one-line laws
  to objects, loops, shared theorem libraries and certificates. See
  `examples/README.md` for the levels and the verified results.
* `examples/reference/`: the reference example (README). `laws check --root=examples/reference`.
* `resources/laws/Laws/Core/Int.rakulaw`: 24 laws on CORE integer
  operations (floor `div`, sign-of-divisor `mod`, `%%`, `max`/`min`, `abs`).
* `t/fixtures/proofs/`: every proof step (`cases`, structured induction
  with `unfold`, `using`, `witness`, `have`/`rewrite`), and invalid
  guidance that is rejected.
* `t/fixtures/reuse/`: a law in one unit established using an exported
  law of an imported unit.
* `t/fixtures/edge/`: soundness edge cases: shadowed operators, type
  objects, division by zero inside the implementation, violated return
  constraints, non-terminating recursion, vacuous premises, circular
  proofs.
