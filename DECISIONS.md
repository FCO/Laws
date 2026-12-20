# Decisions

Architecture decisions, with the evidence behind them. Changes to the
fixed architectural requirements of the specification need explicit
approval. Where the specification could not be followed literally, the
conflict is recorded here.

## D-001 — Rebuild instead of extending the prototype

The existing prototype (now `attic/prototype-0/`) analysed laws and
implementations with regular expressions and string processing over the
source text, rather than with the compiler's own parse and name
resolution. That approach cannot tell a CORE operator from a shadowed or
user-defined one, and it had no termination analysis. Its tests passed,
but its results were not sound in general. It was kept for reference and
not extended. The new frontend works from RakuAST resolution
(`experiments/m0/02-resolution.raku`, `04-identity.raku`).

## D-002 — Pre-screen before any compiler API

`Str.AST` executes BEGIN-time code (`experiments/m0/01-begin-exec.raku`).
A non-executing tokenizer therefore pre-screens every source and rejects
compile-time execution constructs before `.AST` is called. Imports are
never loaded: they are replaced by stub declarations. Residual risk is in
SECURITY.md.

## D-003 — Minimum Rakudo: 2026.09

The verifier relies on RakuAST being the default frontend, so that the
`.AST` of a source matches what the compiler compiles. It also relies on
RakuAST's `resolution` and `compile-time-value`, which identify CORE
routines by identity. Earlier releases differ in node shapes. The
semantic foundation is versioned against the tested release
(`RAKUDO-TESTED`). Supporting another release means running the
differential tests on it.

## D-004 — Installed law files live in `resources/laws`

Experiment: zef preserves custom META6 fields (`provides-laws`) and
installs `resources/` (with hashed names, readable through
`$dist.content`), but does not install a top-level `laws/` directory.
Projects may keep law files in `laws/` for development. Distributed
theorem libraries put them in `resources/laws/` and list them in
`resources` and `provides-laws`. Laws::Core follows this.

## D-005 — Law files are desugared to Raku and analysed by RakuAST

There is no separate parser for law bodies. `law` / `lemma`
declarations become ordinary subs and quantifiers become marker calls. A
`Rewrite` maps every position back to the original. So law bodies have
exactly Raku's syntax, precedence and name resolution: for example, Raku
itself rejects `a max b || c` as ambiguous. No slang is needed for
`.rakulaw` files. The `smt { }` DSL is a real slang. Slang experiment:
`experiments/m0/slang`.

## D-006 — Unicode connectives in a separate module

Importing new operator symbols after a slang has been installed discards
the slang. `¬ ∧ ∨ ⇒` therefore live in `SMT::Connectives`, which must be
`use`d before `use SMT`.

## D-007 — Exceptions are named `*Error`, not `X::…`

Declaring `X::Syntax`-like classes inside unit modules collided with CORE
`X::` symbols ("Merging GLOBAL symbols failed"). Exceptions are called
`SortError`, `ParseError`, `UnsupportedError` and so on.

## D-008 — SAT models are validated by exact evaluation

A model of the negated goal may be spurious, for example because a
recursive function is uninterpreted beyond the unfolding depth. REFUTED
requires that exact evaluation of the law at the model's values gives
False or a failure. Otherwise the result is UNKNOWN, with an explanation.

## D-009 — Recursive definitions need admissibility

Equations of recursive definitions are used as ground unfolding
instances. That is sound only for terminating, failure-free definitions,
which are proved first (decreasing non-negative integer measure). Mutual
recursion is UNSUPPORTED.

## D-010 — Deterministic automatic fact selection

A theorem may automatically use exported theorems of the units it imports
(verified first), and earlier theorems of its own unit (lemmas first, then
by position). This is independent of verification order and acyclic by
construction. Explicit `using` may name any visible theorem, with cycle
detection.

## D-011 — Analyses compile modules under private package names

`.AST` installs packages and exports into the process's GLOBAL. Two
analyses of a module with the same name in one process collided ("symbol
&double has already been exported"). Each analysis therefore compiles
`unit module X` as `unit module LAWS-ISOLATEDn::X`.

## D-012 — Automatic induction fallback

The specification makes automatic proving the default. When the direct
attempt fails and the law involves a recursive definition, natural-number
induction on each `UInt`-like parameter (at most `max-induction-vars`) is
tried automatically. The reference `sum-formula` is therefore PROVEN even
without its proof file. The proof file still documents the intended
strategy.

## D-013 — No `laws certify` / `laws verify` before they are real

They were withheld until Milestone 8, because placeholder success is
forbidden. They now exist (D-022), and they claim only what they check.

## D-014 — Every proof-engine query starts from a reset solver

Evidence: the same query (`div-mod-identity`) was `unsat` in 1 s on a
fresh Z3 session and `unknown` (timeout) when repeated in the same session,
even inside push/pop. Results depended on verification order. The engine
therefore sends `(reset)` and re-applies its options before every query
(`SMT::Solver.reset`). The process is still reused. Goals are also tried
first without automatically selected facts, and then with them (D-010).

## D-015 — Lists are an algebraic datatype, not the SMT sequence theory

`experiments/m5/02-z3-seq.smt2` shows that the Z3 sequence theory answers
`unknown` (after ~20 s) on induction steps that the datatype encoding
(`03`, `08`) decides in 0.1 s. Lists are `List.E = nil | cons(hd, tl)`, and
the foundation functions are `define-fun-rec`. The cost is that list
equality is structural. That is exactly `eqv` on Lists of the same element
type.

## D-016 — `IntList` / `BoolList` instead of `Int:D @xs`

`Int:D @xs` admits lazy arrays, arrays with holes and `Array[Int]`, and an
Array is never `eqv` to a List (`experiments/m5/06`). The domain is
therefore the trusted subsets `Laws::Types::IntList` / `BoolList`: a defined,
eager List of defined elements of exactly the element type. They are
recognised by identity, not by name, so a look-alike subset is not
interpreted. `Laws::Types` is part of the TCB and is really loaded; all
other imports are stubbed.

## D-017 — Itemization is not guessed

`[+] $xs` reduces the single item when `$xs` holds a List in a scalar
container (the result is `.elems`), and whether a routine's result is
itemized depends on its callers (`experiments/m5/07`). Reductions are
accepted only on operands that are certainly not items: list literals,
method results, slices, `|$xs`. The rest is UNSUPPORTED with the
explanation.

## D-018 — An index past the end is unmodelled, not a failure

`$xs[$i]` past the end yields `Any`, not a Failure (and `Nil` passes a
`--> Int:D` return check), whereas a negative index is an `X::OutOfRange`
Failure. Indexing has the range precondition `0 <= i < elems`. An
evaluator failure past the end is marked *unmodelled*: it is never
confirmed as a counterexample, and such a law is reported as UNKNOWN,
never REFUTED or PROVEN.

## D-019 — Foundation lemmas are proved, then used as ground instances

`elems(xs) >= 0` is proved by structural induction (two solver queries) the
first time it is needed, then used. It is never assumed. Quantified lemmas
make Z3 answer `unknown` on satisfiable queries, and slow down valid ones.
The engine therefore tries, in order: no facts (short budget); selected
facts plus ground instances of the lemmas for the `elems` terms of the
query; and, only if neither decides, the quantified lemmas. Satisfiability
queries (vacuity, witnesses) never get them: every model of the exact
recursive definitions satisfies them.

## D-020 — Objects: immutable records with exact-class dispatch (M7)

`experiments/m7/01` shows that a subclass can override any method,
accessors included, and that its instances bind to `Point:D`. A method
call is therefore interpreted only when the receiver's class is known
exactly: an object built with `C.new`, `self` (each method, including each
role method, is analysed for every concrete class that has it), or a
parameter with `where { .WHAT === C }`. Analysed classes are immutable,
use the default constructor, and have no parents. An object is then the
record of its attributes, and the attribute constraints are invariants.
Laws over a role are instantiated per analysed class doing it, and each
result is named `law[Class]`, so a role law never claims more than the
classes it was checked for.

## D-021 — Role bodies may contain declarations only

A role's body block runs when the role is composed, at compile time. The
pre-screen therefore accepts `role` only when its body consists of
`method`/`has`/`submethod`/`multi`/`proto` declarations, and `does` only in
class headers. `class` declarations are accepted: composing a class runs
no user code. Traits are restricted to CORE ones, since declaring a
`trait_mod` is refused.

## D-022 — Certificates are re-derived and re-solved, not replayed proofs (proof checking: see D-032)

z3 proofs have no checker here. cvc5 refuses Alethe for Laws queries, and
CPC needs Ethos, which is not installed (`experiments/m8/NOTES.md`). A
certificate therefore records the exact queries and binds them to digests
of the sources. Validation re-derives the queries from the current sources
(so stale certificates are rejected), and re-solves them in fresh processes
with every installed solver. The trust level, `solver-trusted` or
`cross-checked`, says which. Proof objects in a format without an installed
checker make validation fail, rather than being silently ignored.
`proof-checked` is defined but never produced until a checker is integrated
and tested.

## D-023 — Shared process protocol for solver adapters

`SMT::Solver::Process` (a role) holds the pipe protocol. The adapters supply
their command line and their solver-specific behaviour. For cvc5:
`--interactive` (otherwise the process exits after the first error reply),
`:tlimit-per` instead of `:timeout`, `(reset)` written without awaiting a
reply (it also resets print-success), and `(set-logic ALL)` before the
first command.

## D-024 — Controlled mutable state is SSA over statement-level assignments

Reassignment of a routine's own untyped `my` scalars, as whole statements
(`=`, `op=`, `++`/`--` on Int, optionally guarded by `if`/`unless`), is
rewritten into fresh bindings. The values are the same as Raku's, provided
no closure observes the container. A reassigned variable appearing in any
closure is therefore UNSUPPORTED (`experiments/m9/02`). Assignments inside
expressions, to parameters, to attributes, or to outer variables remain
UNSUPPORTED.

## D-025 — Loops are folds; generalization lemmas are proved, not assumed

See `experiments/m9/NOTES.md` §03. Only loops with one Int/Bool accumulator
and a non-itemized source are interpreted. The accumulator generalization
lemmas are proved by induction before use, and recorded with the
foundation lemmas, so certificates cover them. Loops needing other
invariants are not proved, and no invariant annotation language was
invented: the specification excludes runtime contract instrumentation, and
plain Raku has no syntax for invariants.

## D-026 — Statement modifiers are never dropped

A soundness defect found in M9: statement modifiers were ignored at every
extraction site. All sites now require `plain-stmt`, and the fix is covered
by tests. Assignments interpret `if`/`unless`.

## D-027 — Bound invariants for folds are candidate lemmas, proved first

For each Int fold and each integer constant of the routines involved (and
0, at most four), the engine tries `a >= c => fold(ys, a) >= c` and the `<=`
form by structural induction, with a 3 s budget per query. Only proved
candidates are used. This makes running maxima and clamps provable without
an annotation language. The cost is bounded: at most 8 candidates, each
needing 2 queries, per fold.

## D-028 — Lexicographic termination over pairs of measures

When no single measure decreases, pairs (p1, p2) of Int parameters and
lists (`.elems`) are tried, requiring at each call
`(0 <= a1 < p1) or (a1 == p1 and 0 <= a2 < p2)`. This is well-founded on
Z x Z: the first component changes only into the naturals, decreasing, and
between its changes the second decreases in the naturals. Ackermann is
admitted. Swapping arguments (`spin($b, $a)`) is not.

## D-029 — Isolation runs the verifier itself, not a separate analysis worker

A worker returning serialized IR would need an IR reader: a new trusted
component. It would protect the host no better than sandboxing the whole
verifier, and result integrity no better either, since hostile code in the
worker could forge the IR. `--isolated` therefore re-executes `laws check`
under `sandbox-exec`, with a private copy of the verifier's library
(precompilation writes files) and no cache or reproduction. Its claim is
limited to host protection.

## D-030 — FatRat yes, Rat no; zero denominators are unmodelled

See `experiments/m9/NOTES.md` §08. A zero denominator is a precondition
whose violation is *unmodelled* (like an index past the end, D-018), never
a confirmed failure, because Raku does not fail there. Foundation 0.4.0.

## D-031 — Arrays and Hashes stay unsupported

See `experiments/m9/NOTES.md` §09. A value model would be unsound under
aliasing, and a heap model is out of scope.

## D-032 — `proof-checked`: Ethos on cvc5 CPC proofs, bound by --reference

Ethos 0.3.0 is the exact commit cvc5 1.5.0 pins. Proofs are printed with
`--proof-print-reference` and checked with `--reference=<query>` and
`--require-proof-of-false`. Only `correct` counts, and `incomplete` (the
`trust` rule) does not. A proof may come from a subset of the assertions
(without quantified facts, or without quantified assertions at all) when
cvc5 cannot prove the full query, which happens on nonlinear steps. It is
still checked against the full query. See `docs/tcb.md` for what this adds
to the trusted base.

## D-033 — Theorem selection in tiers; e-graphs choose instances

Combinations of individually harmless facts can make the solver loop
(`sum-reverse` timed out with `reverse-append` and `append-assoc` present).
The engine tries cheap tiers first: no facts, an e-graph, all facts with a
short limit, each fact alone, all facts with the full limit, then all but
one. The e-graph (`Laws::EGraph`) saturates an equation with the proved
equational facts. It passes the solver only the ground instances it used,
so it is outside the TCB. Relevance now also counts symbols reached through
the definitions, so a wrapper like `rev = .reverse` sees the library's laws.

## D-034 — Num as IEEE binary64; FatRat/Num lists; read-only Arrays; Nat

Foundation 0.5.0. Num is SMT `Float64` with RNE, and is differentially
tested on special values, subnormals and the extremes. Division by any
zero is an actual failure in Raku, so it is a precondition. Rat stays
rejected (D-030), and decimal literals are rejected with a hint. Lists of
FatRat and Num use `eqv`, which agrees with SMT `=` (NaN eqv NaN, -0e0 not
eqv 0e0). `IntArray`/`BoolArray` are read-only: mutation is rejected, and
holes and laziness are excluded by the type (D-031 revisited: with no
mutation in verified code, aliasing is unobservable). `Laws::Types::Nat`
is `Int where * >= 0`.

## D-035 — libz3 backend (opt-in)

`--backend=z3-native` (`SMT::Solver::Z3Native`) gives the same answers as
the process adapter (`t/smt/05`). It has no crash containment and no hard
kill, since time limits rely on `Z3_interrupt`, so the process adapter
stays the default (experiments/m9 §01).

## D-036 — Strings as AsciiStr; hashes as sorted pairs

SMT strings are sequences of code points, and Raku's are graphemes:
`"e" ~ "\x[301]"` has 1 character in Raku and 2 in SMT, and so does
`"\r" ~ "\n"`. The supported domain is `AsciiStr` (ASCII without `"\r"`),
where they agree and which every modelled operation preserves. So
`AsciiStr` membership needs no obligation at call sites or returns.
Hashes are modelled by their pairs sorted by key. The representation is
canonical, the random iteration order of Raku hashes is never observable
in the model, and only order-independent operations are interpreted. The
SMT premise of a hash parameter is sortedness only, and the evaluator
checks full membership before a model is reported. The hash lemmas are
proved by structural induction (base and step queries) and certified like
the other foundation lemmas. The step of `set-swap` (setting two
different keys commutes) depends on the order of both keys against the
head key; one query for it timed out, so it is split into the nine order
cases, plus a query proving that the cases are exhaustive.

## D-037 — Certificates of the standard library are generated in CI

`.github/workflows/certificates.yml` certifies `Laws::Core::*`, validates
the certificates with `laws verify`, and commits them to `certs/` and,
through `tools/package-certs.raku`, to `resources/certs/` (listed in
META6.json), because zef installs only `resources/`. They are used as
described in D-038.

## D-038 — Certificates are replay hints, never evidence

`laws check` and `laws verify` read the certificates in `certs/` and those
installed with distributions (META6 "resources" `certs/*.rakucert`,
including the standard library's), and use each obligation's recorded query
as a hint. For a goal with a hint, the engine rebuilds its query without
solving, under the hint's fact set, in each way its search could pose it.
Only if the text is identical is that query solved, once, by the local
solver. The search over fact tiers is skipped, but every obligation is
still solved here. A stale, modified or forged hint never matches, or is
not proved, so the normal search runs: a hint can make checking slower,
never establish anything. `--no-hints` disables it. A trusted-without-
checking mode (accepting a shipped certificate as is) is not offered: it
would make the certificate's author part of the TCB.

## D-039 — Lean 4 export, outside the trusted path

`laws export-lean LAW` (Laws::Lean) writes a law and the definitions it
depends on in Lean 4: each definition as a `def` whose parameter premises
are proof arguments (every call proves them with `omega`), with
`termination_by` the measure the verifier found, and the law as
`<law>.statement : Prop`. With `--check`, Lean checks the definitions
(their termination included) and the statement, then tries its own
automation (`omega`, `simp_all`, structural induction on list
parameters). A `theorem` is kept only if Lean proves it *and* `#print
axioms` lists nothing beyond `propext`, `Classical.choice` and
`Quot.sound`. The exporter never writes `sorry`, `admit` or `axiom`.

Raku's `div` and `mod` are floor division: they map to `Int.fdiv` and
`Int.fmod`, not to Lean's Euclidean `/` and `%`. Every exported primitive
is differentially tested against Raku's own operators, and exported
definitions against the IR evaluator (`t/laws/9a-lean.rakutest`).

Lean's functions are total (`Int.fdiv x 0 = 0`), where Raku fails. So
`div`, `mod`, `%%`, `[i]`, `[k..*]` and `reduce` are exported as wrappers
that take a proof of their precondition, and a return constraint
(`--> UInt:D`) becomes a conjunct of the statement. Lean thus checks
failure-freedom too. A first version left both out, and Lean "proved"
`Buggy::to-natural-pred`, which Laws refutes (`to-natural` violates its
return type at 0). That case is now a test.

The Lean result is reported (`LEAN-PROVED`, `STATED`, `REJECTED`,
`UNSUPPORTED`) and never changes a law's status: Lean is not in the TCB,
and a Lean-proved law that Laws cannot prove stays UNKNOWN. The fragment
is Int, Bool and lists of them. Strings, hashes, rationals, floats and
objects are refused with the reason.

## D-040 — Local mutable containers and fresh objects (foundation 0.6.0)

Mutation is modelled where its effect is local and can be stated as a
value: a `my @a` / `my %h` built by copying, and an object built by `C.new`
in the same body and held by one variable. Each mutation statement is a
new SSA value (`List.E.store`, `List.E.init`, `tl`, append, cons,
`hash.set`, or the object rebuilt by its constructor). The rebuild reuses
the constructor's checks, which are those of an attribute assignment.
Raku shares containers in non-obvious places: a slip `(|@a,)` shares the
element containers, `.map` is lazy, and `$q = $p` shares the object
(checked in Rakudo 2026.09). So before a container's last mutation, it
may only be read into scalar values. Anything else is UNSUPPORTED rather
than modelled. Indices past the end leave holes (Any) and are outside the
model, like reading past the end. Foundation lemmas about `store` and
`init` (lengths, reading back, push then pop) are proved by structural
induction when a goal needs them, like the hash lemmas. Law bodies may now
contain the same statements as routine bodies, so the standard library
states laws about mutation directly (`Laws::Core::Array`,
`Laws::Core::Hash`).

## D-041 — Soundness fix: element assignment inside an expression

`$xs[0] = 7` parses as a subscript with an *assignee*, not as an
assignment infix. The extractor read it as `$xs[0]`, so
`sub f(IntList $xs) { ($xs[0] = 7) + 0 }` satisfied `f($xs) == $xs[0]`
(PROVEN), while Raku dies ("Cannot modify an immutable List"). A
subscript with an assignee is now UNSUPPORTED in expressions. Element
assignment is modelled only as a statement on a local container (D-040).
Regression test: `xt/laws/94-containers.rakutest`.

## D-042 — Parameters that admit a type object (foundation 0.7.0)

`Int $x` / `Int:_ $x` / `Int:U $x` (and Bool, FatRat, Num) are modelled as
`Maybe.T = undef | some(T)`. Only the operations whose Raku meaning
depends on definedness alone are interpreted: `.defined` (with a check
that the class keeps `Mu.defined`) and `//`. Any other use of the value is
`maybe.val`, whose precondition is definedness. In Raku a type object in
arithmetic warns and acts as 0. That is legal, but it is almost always a
bug, and a law about it would rest on the warning-value semantics. So a
possible violation is an unmodelled failure: the law is UNKNOWN with the
reason, never PROVEN, and never REFUTED. One undef per type is enough
because no interpreted operation can distinguish `Int` from `Bool` (both
are type objects accepted by `Int $x`). `.WHAT`, `===`, smartmatch and
smartmatch against another type can, so they stay UNSUPPORTED
(`$x ~~ Int:D` on an `Int $x` is its definedness). `with … else` is
supported as a routine's result (D-044). `without` is not, because it
takes no else. Rejected alternatives: treating
`Int $x` as `Int:D` (unsound: the law would be stated for fewer values
than Raku passes), and modelling the warning value 0 (it makes laws about
buggy code PROVEN). Tests: `t/laws/93-maybe.rakutest`.

## D-043 — User-written Lean proofs (`proofs/*.lean`)

A law the solver does not prove can be proved in Lean. Laws generates the
statements (module `LawsSpec`, the same translation as `export-lean`).
The user writes theorems whose type is exactly `«X».statement`, or
`«A».statement → … → «X».statement`, where each A must be PROVEN. The
user's file is compiled under the OS sandbox, because Lean meta-programs
run during elaboration. Laws's own checker then replays both modules'
declarations through the kernel (`Lean.Kernel.Environment.replay`, as
lean4checker does). This was tested against `debug.skipKernelTC` with an
ill-typed `addDecl`: the replay rejects it. The checker compares types
syntactically and collects axioms (standard three only, so `sorry` and
user axioms are rejected). This adds a trust level, `lean`, rather than
reusing `solver`: the result trusts Laws::Lean's translation, which was
outside the trusted path before. Reports name it. `--no-lean` turns it
off, results are not cached (the key does not cover proofs/), and
certificates refuse it. The alternatives were rejected:

* Parsing the user's Lean text for forbidden words is unsound (meta-code).
* Trusting the user's `.olean` without replay is unsound
  (skipKernelTC).
* Letting the user restate the law in Lean would need checking that the
  statement means the law.

## D-044 — Conditional statements as a routine's result

A routine body's last statement may be `if` / `elsif` / `else` (the
conditions are Bool, as for `?? !!`) or `with $x { … } else { … }` on a
parameter that admits a type object. Each branch is a block without a
signature that holds one result: an expression, `return EXPR`, or
another such conditional. These are exactly ternaries, and they are
extracted as `If` nodes. The first branch of `with` binds its value as
`$_` (a `Let` of `maybe.val`, used only under `maybe.defined`).

An `else` is required. Without one, the statement's value is Empty
(`()`) when no branch runs, which is not a value of the declared return
type and is not modelled. For the same reason `unless` and `without`
(which take no else) are not results. Rejected alternatives: modelling
Empty as a type error (it is a valid runtime value for `-->` checks
that only fail later), and pointy branches `-> $v { }` (an extra binding
form for no new expressiveness). Statement-level conditionals before
the last statement are D-045.

## D-045 — `if` statements before the result

An `if` / `elsif` / `else` or `unless` statement before a body's result
may assign to the body's earlier scalar locals. It is desugared into
guarded assignments: each branch's guard is bound to a fresh Bool
variable, `g_k = rest_{k-1} && c_k` and `rest_k = rest_{k-1} && !g_k`
(an `If`, so `c_k` is evaluated only under `rest_{k-1}`). The else
branch's guard is the final `rest`. Every assignment `$x = v` in branch
k becomes `$x = g_k ?? v !! $x`, which is exactly the SSA join. When a
branch does not run, every assignment in it is the identity. So a later
condition, evaluated only when no earlier branch ran, sees the values
from before the statement, as in Raku. Partial operations in an untaken
branch generate no obligation, because they sit under the guard's
`If`.

Restrictions: inside branches only assignments to earlier `my` scalars,
which may carry `if`/`unless` modifiers, and nested `if`/`unless`. A
declaration (`my` inside a block is scoped to the block), a loop or a
container mutation is UNSUPPORTED. An assignment must keep the
variable's type. The closure check (`experiments/m9/02`) treats branch
blocks as run in place, not as closures. A variable assigned in a
branch therefore counts as reassigned and must not appear in any
closure. `with` before the result is UNSUPPORTED: its topic is a second
binding form, and `if $x.defined` does the same.
