# Limitations (current)

What the verifier does **not** do. Each item is reported as UNSUPPORTED,
UNKNOWN or TIMEOUT, never guessed.

## Language subset (SEMANTICS.md)

* Values: Int (and `Nat`), Bool, FatRat (exact rationals), Num (IEEE
  binary64), finite eager lists of those (`IntList`, `BoolList`,
  `FatRatList`, `NumList`), read-only Arrays (`IntArray`, `BoolArray`), and
  objects of analysed immutable classes, strings (`AsciiStr`: ASCII without
  `"\r"`), lists of strings (`StrList`), and hashes with AsciiStr keys
  (`IntHash`, `StrHash`, `BoolHash`: lookup, `:exists`, `.elems`,
  `.keys.sort`, `eqv`, `%(|$h, $k => $v)`). Not supported: other strings
  (combining characters and `"\r\n"` make graphemes differ from code
  points), string interpolation, Rat (it degrades to Num), order-dependent
  hash operations (`.keys`, `.values`, `.pairs`), mutation of hashes or
  Arrays, `@`/`%`-sigil parameters (they admit lazy arrays, holes, Maps,
  object hashes, and alias the caller's container), Ranges, and lazy or
  infinite lists.
* Objects (docs/objects.md): immutable attributes, the default
  constructor, no inheritance, and exact-class receivers only. Role laws
  are checked per analysed class, never for unknown subclasses.
* Mutation: only statement-level reassignment of a routine's own `my`
  scalars, and only when no closure sees the variable. No assignment
  inside expressions, to parameters, to attributes or to outer variables.
* Loops: only serial `for` loops over a non-itemized list, with one Int or
  Bool accumulator. No `while`/`loop`/`repeat`, `next`/`last`, or loops with
  more than one accumulator.
* No exceptions, phasers, I/O, dynamic variables or concurrency.
  Concurrent Raku is **not** verified: there is no formal semantics for it
  here.

## Proof automation

* Termination needs a decreasing measure: an Int parameter (staying
  >= 0), the `.elems` of a list, or a lexicographic pair of them. There
  is no mutual recursion, and no user-supplied measures.
* Non-linear integer arithmetic is undecidable. Some true laws end up
  UNKNOWN or TIMEOUT, and lemmas or `.rakuproof` guidance help.
* Loops are proved through proved lemmas: accumulator generalization
  (sum-, product-, all- and any-like loops) and bound invariants
  (`a >= c => fold(ys, a) >= c`, for constants of the routine, e.g. a
  running maximum). Loops that need other invariants are not proved, and
  there is no invariant annotation language.
* Facts are quantified formulas given to the solver. Instantiation is
  heuristic, so a needed fact may still require `using` or `have`.
* Under heavy CPU load, solver timeouts can turn PROVEN into TIMEOUT.
  Results never become wrong, only weaker. `--timeout` raises the budget.

## Evidence

* Certificates are `proof-checked` when Ethos and the CPC signature are
  installed (`LAWS_ETHOS`, `LAWS_CPC`, or `~/.local/share/cvc5-1.5.0/cpc`),
  and otherwise at most `cross-checked`. A certificate carrying proof objects
  is rejected on a machine without the checker.
* The proof structure (induction schemes, cases, normalization) and the
  translation from Raku are trusted code (docs/tcb.md).

## Security

* Analysis runs in-process after a lexical pre-screen. It is not
  advertised as safe for hostile code (SECURITY.md T1).
* Counterexample reproduction needs `sandbox-exec` (macOS) or `bwrap`
  (Linux; untested). A subprocess alone is not considered a sandbox.
