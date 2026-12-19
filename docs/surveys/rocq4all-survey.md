# Rocq4All: a verified checker for Lean and Rocq, and what it means for Heather

Status: **survey and prototype**, 2026-12-17. Source:
[MetaRocq/rocq4all](https://github.com/MetaRocq/rocq4all) at `2daecf4`
(17 Dec 2026), whose `README.md` is the text of the project page
(metarocq.github.io/Rocq4All). File names below are that repository's unless
they start with `crates/`, `docs/`, `issues/`, `lib/` or `scripts/`. Read
against master at `505db54`. Companions:
[`lean-kernels-survey.md`](lean-kernels-survey.md) (Lean's other checkers),
[`definitional-inversion-survey.md`](definitional-inversion-survey.md) (the
injectivity result both projects lean on),
[`../kernel/trust-and-bootstrap-status.md`](../kernel/trust-and-bootstrap-status.md)
and [`../library/export-fragment-design.md`](../library/export-fragment-design.md).
Follow-up is in §6.

Two questions were asked of it: what Heather's kernel can learn from it, and
whether its checker can be made to check Heather's own proofs, so that
Heather's claims have been tested by somebody else's verified tool before
anyone attacks them.

---

## 0. The answer in brief

- **What it is.** A type checker for the theories of Lean and Rocq, written
  and proved in Rocq on a fork of MetaRocq (about 770k lines), extracted to
  OCaml. It reads the NDJSON files `lean4export` writes and checks all of
  Mathlib. Its claim over the other verified kernels is a full row:
  a specification, its consistency in a set model, and a checker proved
  **sound and complete** for it.
- **What the row rests on.** Normalisation and injectivity of type
  constructors are *assumed*, as named hypotheses of the end-to-end theorem.
  Extraction and the OCaml shell are trusted. The fast executable's caches
  are not yet proved; the proved one is several times slower. The README
  says all of this itself (§1.2).
- **The lesson that matters most** is the column Heather does not have:
  **completeness**. Lean's conversion was not transitive, and a checker
  proved consistent could not see it, because consistency says nothing about
  what a checker rejects. Heather tests fragments of completeness
  (`crates/kernel/tests/conv_pair_properties.rs`, `conv_differential.rs`)
  but states it nowhere, for Ψ or for K0 (§3.1).
- **Much of the rest Heather already does**, some of it further than
  Rocq4All: soundness from injectivity without normalisation is *proved* for
  K0, not assumed; K0.5's theorem starts at the bytes of the certificate; the kernel has
  no inductive declarations, so no guard and no positivity checker, which
  are exactly Rocq4All's open items (§2, §3).
- **Can it check Heather?** Yes, through Lean, and it has. Rocq4All's
  proved checker accepts the prototype slice and the closure of the list
  library, and reports both inside the side condition of its proved round
  trip. Its fast executable (whose native worker is unproved) accepts
  those and the 5140 declarations of `lib/kernel_model/`; the proved one
  did not get through that file in an hour. Both refuse a corrupted file.
  The checker was built here with most of Rocq4All's own proofs skipped,
  so the binary is their program but this build did not re-check their
  theorems (§4.4). nanoda, an independent Rust kernel that reads the same
  files, accepts all three and refuses the corrupted one.
  `crates/export` already turns a fragment of Ψ into declarations Lean's
  kernel accepts. `crates/export/prelude/Ndjson.lean`
  (new) dumps what was accepted as a closed environment in the lean4export
  format, which is Rocq4All's input (and con-leche's, nanoda's and the Lean
  Kernel Arena's). `scripts/export-recheck --ndjson` writes the files and
  hands them to the checkers named by `ROCQ4ALL`, `ROCQ4ALL_FAST` and
  `NANODA`. §4 has the route, what was run, and what a verdict means.
- **What a verdict is worth.** An ACCEPT says the *translated* theorems are
  theorems of Lean's theory by Rocq4All's specification. Heather's Rust
  kernel is then not in the trusted base of those theorems; the statement
  translation and a 118-line prelude are. It does not say Ψ's rules are
  sound, and it does not reach the modal layers, codata or
  universe-polymorphic declarations (§4.3).

---

## 1. What Rocq4All is

### 1.1 Four steps

1. **A fully annotated theory with typed conversion** (`pcuic/`). Typing and
   conversion are defined together, conversion carries the type, and the
   syntax is annotated enough that uniqueness of typing and the boundary
   lemmas are direct. Typed conversion is what lets η for records, including
   empty records, be a rule: MetaRocq's untyped conversion blocked that for
   years.
2. **Consistency in a set model** (`setmodel/`): IZF with universes, in
   three layers (core, mutual inductives, nested inductives encoded into
   mutual ones), parametrised by an abstract positivity criterion and an
   abstract guard condition.
3. **Declarative conversion is comparison of typed, η-long deep normal
   forms** (`pcuic/theories/Conversion/`). A function is η-expanded at its
   product type, a record at its record type, and a proof of an `SProp`
   proposition normalises to a form that depends only on its type. η and
   proof irrelevance become syntactic comparison. From there the checker
   moves to the unannotated syntax the provers export, checked
   bidirectionally.
4. **An efficient checker**, each optimisation justified against the
   annotated theory (`safechecker/`): lazy unfolding, sharing, native
   numerals, an "almost-untyped" production conversion proved to answer
   `true` exactly when two terms *of the same type* are convertible.

The theory: algebraic universes with cumulativity written as explicit lifts
and checked by a formalised Bezem–Coquand loop checker; `SProp`; an `SProp`
equality that eliminates into any motive; an `SProp` accessibility predicate
whose fixpoints do not compute; η for functions and records; mutual and
nested inductives; `fix`/`match` with an abstract guard (Lean's recursors
are translated to them); primitive projections; Lean's quotients; `Nat` and
`String` literals. Lean's `Prop` is checked as `SProp`.

### 1.2 Proved, assumed, trusted

Their own table (README, "Related work"), with Heather's reading of each
cell:

| Checker | Specification | Consistency | Soundness | Completeness |
|---|---|---|---|---|
| Lean kernel, Rocq kernel | no | no | no | no |
| Lean4Lean | partial (no inductives) | no | partial | no |
| con-leche | no | yes | no | no |
| MetaLean | partial (no nested inductives) | yes | yes | no |
| MetaRocq | partial (no η: untyped conversion) | no | yes | yes, assuming strong normalisation |
| Rocq4All | yes | yes | yes, assuming normalisation and injectivity | yes, same assumptions |

What stands under Rocq4All's row:

- **Assumed.** The extracted entry point's theorem (`run_unified_main_sound`,
  `safechecker/theories/pipeline/TemplateNestedExportPipeline.v`) takes a
  "kernel certificate" hypothesis bundling a well-formed environment, deep
  normalisation, injectivity of type constructors and injectivity of
  declarative comparison. They follow Lennon-Bertrand in keeping the two
  apart: injectivity is enough for soundness, normalisation is needed only
  for completeness and termination. The plan is logical relations.
- **Trusted.** Rocq's extraction to OCaml, `pipeline/main.ml` and its shell,
  the OCaml realisations of primitives, the OCaml compiler.
- **Not yet proved.** The caches and data structures of the fast executable;
  the nested-recursion cases of the Lean guard ("still need a general typing
  certificate"); Rocq's real guard condition (the self-check of their own
  proofs runs with a shape-only guard, because Equations needs more than the
  structural one).
- **Outside the set model.** Cofixpoints, primitive values, mixed
  `Prop`/`Type` mutual blocks.
- **Not supported.** Template polymorphism and `Prop ≤ Type`, which is why
  larger Rocq libraries are out of reach. Lean is the better-served input.
- **Partial.** The checker is a partial function: no verdict if it does not
  terminate.

That list is longer than the table suggests, and the project publishes it:
`TO_REVIEW.md` is a megabyte of "spec changes awaiting review", with what
needs the human's ruling, what was decided without one, and what is still
assumed. That habit is itself a lesson (§3.7).

### 1.3 The file format

The input is a dialect of lean4export's NDJSON (3.1.0). The format is not
described by a parser: it is *defined by a printer written in Rocq*, and the
parser is proved to invert it (`parse_print_env_canon`,
`print_env_injective`, `parse_print_parse`, `dialects_disjoint`;
`export/FORMAT.md`). The theorem is stated on the bytes of the file, in the
manner of CakeML, and a back-translation lets a reader see the checked
statement in the source prover's terms. For Lean input, the proved round
trip has a side condition, `lean_admissible` (`export/theories/LeanAdmissible.v`).

### 1.4 Cost

Their table, one worker: Mathlib in about fifty minutes with the fast
executable against forty-five for Lean's kernel and fifteen for con-leche;
CSLib in twenty minutes fast and over two and a half hours with the proved
extraction. Translation into their own syntax is about a third of the fast
runs. Peak memory is about twenty gigabytes on CSLib. A full build of
the proofs is hours (CI allows six); the checker binary alone needs the
definitions, not the proofs (§4.4).

---

## 2. Heather in the same table

The same four columns, for Heather's four checkers
([status](../kernel/trust-and-bootstrap-status.md),
[ledger](../kernel/type-theory-ledger.md)):

| Checker | Specification | Consistency | Soundness | Completeness |
|---|---|---|---|---|
| Ψ kernel (`crates/kernel`) | prose: DeLaM ch. 04–06 and the ledger; heather-coq covers part | no | no; tested differentially | no; tested on generated pairs |
| K0, Rust (`crates/core-kernel`) | `Declarative.lean`, by agreement with its twin | by agreement with its twin | no; `diff = 0` against the Lean twin on every corpus | no |
| K0, Lean (`k0_lean`) | yes, `Declarative.lean` | yes for the bounded hierarchy (`--max-level 3`, a `ZFSet.{4}` model) | yes, **unconditional** (`checkEnv_sound`): injectivity is proved in a domain model, normalisation is not used | no statement |
| K0.5 (standalone ELF) | the same, transcribed into Heather | none of its own; the level bound is a premise | yes, for the proved program on the `.k0` text path in Heather's machine model; the emitted file is not yet tied to it (`issues/k0-5-file-trust-boundary.md`) | no statement |

The maintained form of this table, with the theorem names, is in
[`../how-heather-earns-trust.md`](../how-heather-earns-trust.md) §2. Read
against Rocq4All's row:

- **Heather is ahead on soundness for its small kernel.** Rocq4All assumes
  injectivity; K0 proves it, by the route of
  [`definitional-inversion-survey.md`](definitional-inversion-survey.md),
  and so its soundness has no normalisation hypothesis at all. K0.5 also
  goes at the part Rocq4All trusts: there is no extraction step, and the
  theorem is about the machine code that reads the certificate. What it
  still leaves open is in `issues/k0-5-file-trust-boundary.md`.
- **Heather is behind on scope.** K0's theory is a small fixed-former
  calculus; Rocq4All's is the whole of Lean. And the kernel people actually
  run, Ψ, has neither a machine-checked specification nor a soundness proof.
  Its record includes a real soundness bug in the conversion memo
  (`issues/conv-verdict-memo-crosses-scopes.md`) and a verdict-cache bug
  that K0 caught.
- **Heather has nothing in the last column.** Not for Ψ, and not for K0,
  whose theorem is one-directional.
- **Consistency is bounded** (`--max-level 3`) where theirs is for the
  whole hierarchy. That is a difference worth stating whenever the word
  "consistent" is used in public.

---

## 3. Lessons for the kernel

Another thread is changing `crates/kernel` during this survey, so nothing
here was applied there. Each lesson that asks for work is an issue (§6).

### 3.1 Completeness is a property, and its failures are invisible to soundness work

Rocq4All's opening argument is a concrete history: Lean's definitional
equality was not transitive, so neither was its kernel's conversion nor
con-leche's. Two terms could each be convertible to a third and not be
recognised as convertible to each other. Valid proofs were rejected, and a
machine-checked consistency proof of con-leche could not notice. Their
summary: *consistency is the memory safety of a checker*.

Heather's users meet this class of failure more often than a soundness bug:
a proof that should check and does not, or checks after an unrelated edit
and stops checking after another. Where Heather's conversion could be
incomplete, by construction:

- **Fuel.** `OutOfFuel` is a distinct answer and the differential suite
  holds "fuel never flips a verdict". That is the right design. The gate
  still turns an exhausted budget into a refusal, so the accepted set
  depends on a constant.
- **Heuristic order.** `eta_before_unfolding`, the lazy-δ meet and head
  comparison before unfolding all try a cheap route first. Each must *fall
  through* on failure and never answer "not convertible". Rocq4All's rule is
  that an optimisation is a derived conversion: it may say yes early, and a
  no has to come from the reference path.
- **Type-directed arms at a computed type.** Irrelevance at `Unit`, `SEq`,
  `Squash` and `Empty` fires on the type conversion is handed. If two call
  sites compute that type differently (one sees a neutral, the other its
  unfolding to `Unit`), the same pair gets two verdicts
  (`issues/conversion-proof-compared-at-computed-type.md` is this shape).
- **`Wf` at an open tag** and other places where β is restricted.

What to take:

1. **State it.** For K0 there is a declarative relation already; the
   missing theorem is "declaratively convertible and enough fuel implies
   `conv` says yes". Rocq4All's split says what it costs: soundness needed
   injectivity (done), completeness needs normalisation, which K0 cannot
   prove of itself but `k0_lean` can attempt in Lean for the bounded
   hierarchy, or carry as one named hypothesis the way Rocq4All does. Even
   the conditional theorem would rule out a non-transitive `conv`.
2. **Test it on real queries, not only generated ones.** The existing
   property tests perturb generated well-typed terms. The library's own
   conversion queries are a better corpus: record accepted pairs `(a, b)`
   and `(b, c)` at one type and scope during a sweep, then ask `(a, c)` and
   `(b, a)`. A failure is a transitivity or symmetry counterexample in
   terms somebody wrote. This is a `--long` self-check in the style of
   `crates/kernel/src/checks.rs`.
3. **Say "sound" and "complete" separately in the docs.** The ledger marks
   which rules are proved and where; it has no mark for "the algorithm
   decides this rule".

### 3.2 Typed conversion, and what a cache key has to carry

Heather's conversion is type-directed in both kernels, the same family as
Rocq4All's. Their step 3 is the cleanest account of why this is right: with
η and irrelevance, equality of terms is equality of *typed* normal forms,
and an irrelevant proof's normal form is a function of its type alone.

The consequence for engineering is that **an untyped pair is not a sound
cache key**. Heather learned it as a bug: the verdict memo was keyed without
the type scope, and with `Unit` irrelevance that gave a closed inhabitant of
`Empty` (`issues/conv-verdict-memo-crosses-scopes.md`). Rocq4All's
"almost-untyped" conversion is the principled version of the same
optimisation: it drops nearly all type information, and the theorem says
under which precondition that is allowed (both sides have the same type).
For each of Heather's shortcuts (pointer equality, closed-pair memo, shared
cross-gate memo, syntactic equality on boxes) the equivalent sentence should
be written beside the code: *this key is enough because …*.

Their sharing note (`docs/argument-comparison-sharing.md`) also restricts
the trusted layer's cache to **positive** answers, after a review asked for
it. Heather's closed-pair memo already does ("exhaustion is not a verdict,
and a refusal is not worth a table", `crates/kernel/src/conv.rs`); the
agreement is worth recording as a rule rather than a comment.

### 3.3 Soundness needs injectivity; normalisation is a separate debt

Rocq4All separates the two assumptions and says which theorem uses which.
Heather's K0 work already embodies the first half. The useful habit is the
naming: in Heather's trust docs, normalisation of Ψ's theory appears as a
background fact (the kernel "terminates on well-typed input"), not as a
named assumption with a list of what depends on it. What depends on it is
exactly completeness and termination, and nothing in the soundness story.
Stating that would let the soundness claims be made without it.

### 3.4 Accelerations are derived conversions; the reference stays untouched

`docs/nat-whnf-rule.md` is the record of a temptation refused. Native `Nat`
arithmetic was to be added as a weak-head rule of the reference reducer; the
note finds that this would make the specification depend on a registration
table and break the completeness development, and stops. The outcome
(`NATLIT_LOG.md`): each native operation is *registered* only after the
reference checker validates the imported implementation against the
equations that define it, and the fast path is then a theorem about the
unchanged reference.

Heather has the same architecture in engineering form: `oracle::conv_term`
over `reduce.rs` is the rule-for-rule reference, the value machine and the
native `Nat`/`BitVec` paths are checked against it differentially, and
`lib/`'s kernel model proves some evaluator shortcuts. Two things to take:

- the **registration check**: an accelerated operation is validated against
  its defining equations by the reference path when it is installed, so a
  wrong table is a refused start-up rather than a wrong verdict;
- the **two executables with honest labels**. "Rocq4All (safe)" and
  "(fast)" are both published, with which is proved. Heather's analogue is
  a mode that gates with the oracle path alone (slow, the reference) beside
  the default, so that "checked by the reference conversion" is a thing a
  release can say about the library.

### 3.5 No inductive declarations is an advantage, with one exception

Rocq4All's unfinished parts are the guard condition, nested positivity and
template polymorphism: everything that comes from the kernel accepting
user-declared inductive types and fixpoints. Heather's kernel accepts
neither. Its formers are fixed (`W`, `Wf`, `IWf`, `M`, Σ, `Id`, …) and
recursion is an eliminator. That is the strongest structural argument
Heather has, and the comparison makes it concrete: the two hardest open
problems of the most complete verified kernel are problems Heather's kernel
does not pose.

The exception is `Wf`: a container-style former with definitional rules
that no other prover has natively. It is where Heather's export needs
per-instance realisation and an exactness caveat (β at an open tag,
`docs/library/export-fragment-design.md` §5.1), and it is the former a
second opinion is least able to check. Its metatheory is the part of Ψ that
most needs a model of its own.

`Acc` is a related point. Their `SProp` accessibility with fixpoints that
unfold only when the structural argument is relevant is the design
`issues/squashed-termination-evidence.md` asks about, with a paper trail
(Felicissimo et al.) and now a formalised conversion rule (`conv_fix`).

### 3.6 The input format is part of the theorem

Rocq4All defines its format by a verified printer and proves the parser its
inverse, so "the file says X" has a meaning independent of the parser's
code, and a back-translation shows the reader what was checked. Heather's
K0.5 has a verified parser from bytes; the Lean twin's `Wire.lean` is
unverified and statement readback is open (Gap B2 of the trust status).
Their shape is the one to copy for B2: a printer in the specification,
`parse ∘ print = id`, printer injectivity, and a tool that prints a root's
statement from the certificate for a human to read.

### 3.7 Process: who rules on the specification

The project is, by its own "Use of AI" section, largely AI-written proofs
under human-owned specifications, which is Heather's situation. The
controls they built are cheap and specific:

- **`TO_REVIEW.md`**: every change to a *statement* (a rule, a theorem, an
  assumption) goes into a ledger of things awaiting the human's ruling,
  separate from the proofs, with decisions taken without a ruling listed as
  such. Design notes end in an explicit STOP when they reach a choice that
  is the human's.
- **Review-surface files**: the headline theorems restated as small module
  types (`ConsistencySpec.v`, `CheckerConsistencySpec.v`), so a reviewer
  reads a page, not the development.
- **Closure checks in CI**: fail on any `Admitted` (`checktodos.sh`); list
  statements proved in one place and still assumed in another
  (`checkclosure.py`); check that every file is built
  (`tools/check-build-coverage.py`); archive `Print Assumptions` of the
  main theorems.
- **Extension discipline**: rule first, then the model, then the checker.
  An interaction shows up as a failing proof instead of a bug report.

Heather's ledger and trust status do part of this. What is missing is the
separation: a short, human-owned list of *statements* (Ψ's rules, K0's
`Declarative`, each root theorem) whose changes are flagged for review
apart from the thousands of lines that prove or implement them.

### 3.8 What does not transfer

Explicit universe lifts and the loop checker solve cumulativity and
polymorphic constraints, which Heather's non-cumulative Tarski universes do
not have. The translation of recursors to `fix`/`match` exists to share one
checker between two provers. The set model's size comes from inductive
schemes. None of these is a model for Heather.

---

## 4. Rocq4All as a checker of Heather's proofs

### 4.1 The route

```text
Ψ (Heather's kernel terms)
  └─ crates/export ──► Hx ──► .hxk (hash-consed node table)
       └─ Lean, prelude/HxKernel.lean: rebuild each Expr, addDecl   (Lean's kernel accepts or rejects)
            └─ prelude/Ndjson.lean: LeanExport.dumpEnv              (lean4export NDJSON, closed environment)
                 └─ rocq4all checker.exe --lean                     (ACCEPT / REJECT / DECLINED)
```

The pieces up to Lean's kernel existed
([`export-fragment-design.md`](../library/export-fragment-design.md)). This
round added the last two and made the first run on current Lean:

- `prelude/Import.lean` was split: `HxKernel.lean` is the reader and
  `Import.lean` a ten-line entry point, so a second entry point can share
  the reader.
- `prelude/Ndjson.lean` replays a `.hxk` and calls Lean's own exporter
  (`LeanExport.dumpEnv`, part of Lean since 4.35) on the names that were
  accepted. The file holds those declarations and everything they mention:
  the prelude `Hx.lean` and the part of Lean's `Init` it uses.
- Two portability fixes: `addDeclCore` takes one more argument in Lean 4.35
  (the reader now elaborates against either signature), and Lean 4.35 will
  not start under the script's old 8 GiB address-space rail.
- `scripts/export-recheck --ndjson` writes `Exported.ndjson`,
  `Sweep.ndjson` and `KernelModel.ndjson`, and hands each to the checkers
  that are set, under rails, and reports the verdicts: `ROCQ4ALL` (the
  proved `checker.exe`, on the files of `ROCQ4ALL_FILES`), `ROCQ4ALL_FAST`
  (`fast_checker.exe`) and `NANODA`.

The Lean dialect is the right door. Rocq4All's Rocq side has no unit η in
the source theory, checks fixpoints with a shape-only guard for now, and
lacks template polymorphism; its Lean side is what checks Mathlib.

The same NDJSON files are what con-leche, nanoda, Lean4Lean and the Lean
Kernel Arena read ([`lean-kernels-survey.md`](lean-kernels-survey.md)), so
this one step opens all of them.

### 4.2 What was run

On 2026-12-17, by `scripts/export-recheck --ndjson` with Lean 4.35.0 (from
nixpkgs), on a 4-core, 15 GiB machine:

| file | what it holds | Lean 4.35 kernel | NDJSON | nanoda 0.4.33 | Rocq4All, proved | Rocq4All, fast |
|---|---|---|---|---|---|---|
| `Exported` | the prototype slice (`crates/export/tests/nat_fragment.rs`) | 77 accepted, 0 rejected | 4.5k records, 0.25 MB | 167 declarations, no error | ACCEPT, admissible, under a second | ACCEPT |
| `Sweep` | the closure of `lib/std/data/list.hthr` | 945 accepted, 0 rejected | 68k records, 3.7 MB | 1048 declarations, no error | ACCEPT, admissible, over a minute, 5.4 GiB | ACCEPT, seconds |
| `KernelModel` | `lib/kernel_model/` (the proofs about Heather's own evaluator shortcuts) | 5140 accepted, 0 rejected | 391k records, 22.5 MB | 5298 declarations, no error, in seconds | **no verdict**: stopped at the one-hour CPU rail, still translating | ACCEPT, 5242 declarations, about a minute, under 1 GiB |
| `Control` | the sweep and one false step (β at an open tag) | exactly that declaration rejected | not written as a passing file | | | |
| corrupted `Exported` | one numeral of a proof changed in the NDJSON by hand | | | refused (a definitional-equality assertion fails) | REJECT; `--bisect` names `Heather.main.big` | REJECT |

nanoda ([ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib) at
`7aa17cf`) is an independent kernel for Lean's theory in Rust. Its counts
are larger than Lean's because they include the prelude and the part of
`Init` in the file. It was run with no axiom permitted and with its `Nat`
extension on (`NANODA=…` in the script).

Each NDJSON file is a closed environment: the Heather declarations as
definitions, the prelude, and the part of `Init` they mention. None holds
an axiom, a quotient primitive or an opaque constant. The no-projection
part of `lean_admissible` (no `proj` in the type of an inductive, a
constructor or a recursor, or in a recursor rule) holds on all three, by a
script over the records; its other parts were not checked.

**Rocq4All** ([MetaRocq/rocq4all](https://github.com/MetaRocq/rocq4all) at
`2daecf4`, built as §4.4 says) was run as two executables:

- **Proved**: `pipeline/checker.exe --lean FILE` (`ROCQ4ALL=…`). This is
  the extraction of the checker the theorems are about. On a Lean export
  it also says whether the file meets `lean_admissible`, the side
  condition of the proved round trip between the file and what was
  checked (§1.3). `Exported` and `Sweep`: `admissible: the round trip is
  proved (lean_roundtrip_proved)`, then `ACCEPT`. With `--explain` it adds,
  for both, `agrees: the checked environment is the input up to the normal
  form`.
- **Fast**: `pipeline/fast_checker.exe --lean --template-first FILE`
  (`ROCQ4ALL_FAST=…`). The same translation and inductive checking, with a
  native locally-nameless worker for ordinary constants; that worker and
  its declaration index "have no correctness proof"
  (`prototype/fast-checker/README.md`). It does not print the
  admissibility line. All 5215 constants of `KernelModel` went through the
  native worker, none through the fallback.

**`KernelModel` has no verdict from the proved checker.** After an hour of
CPU it had checked nothing: stack samples put it in the translation of the
Lean input into its own syntax (`LeanTranslate`, an interning table
compared structurally), with memory flat at about 160 MB. That step is
superlinear in a file of 391k records; the fast executable's compact
importer does it in under half a minute. `checker.exe --lean
--template-first`, the proved checker behind the faster importer, accepts
`Exported` and `Sweep` (the latter four times faster than plain `--lean`)
and was in the same step on `KernelModel` when stopped after 35 minutes.
So the script gives the proved checker `Exported` and `Sweep` by default
(`ROCQ4ALL_FILES`). This is a cost of their importer on a large file, not
a property of Heather's terms; it is worth reporting to them with the
file.

**The negative control** is the same corrupted `Exported` nanoda refused:
both executables answer `REJECT`, and they also reject a corrupted copy of
Rocq4All's own fixture (`pipeline/fixtures/lean/NestedPipeline.ndjson`, a
theorem given its type as its proof), which they accept uncorrupted.

**Reading a statement back.** nanoda's printer writes any declaration of
the file as text, which is what a person checks an exported theorem
against. The first attempt showed why this matters: the reader named every
binder `x`, so commutativity of addition printed as
`(x x : Hx.Nat) : Hx.Id Hx.Nat (add x x) (add x x)`, correct in its indices
and unreadable. `HxKernel.lean` now names a binder by how deeply binders
nest in its body, so no binder shares a name with one in scope, and the
same file prints (`NANODA_PRINT` in the script):

```text
def Heather.nat.Nat.add_comm (x1 x0 : Hx.Nat) :
  Hx.Id Hx.Nat (Heather.nat.Nat.add x1 x0) (Heather.nat.Nat.add x0 x1)
def Heather.list.List.len_append (x2 : Type 0) (x1 x0 : Heather.list.List x2) :
  Hx.Id Hx.Nat (Heather.list.List.len x2 (Heather.list.List.append x2 x1 x0))
    (Heather.nat.Nat.add (Heather.list.List.len x2 x1) (Heather.list.List.len x2 x0))
```

Heather's own binder names would read better still; the `.hxk` format does
not carry them.

Not run: con-leche and Lean4Lean on the same files. They read the same
format, and that matrix is an item of the follow-up issue.

### 4.3 What a verdict means

An ACCEPT of `X.ndjson` by a checker with Rocq4All's theorem says: every
declaration in the file is well-typed in Lean's theory as Rocq4All
specifies it, given their assumptions (§1.2). For a Heather theorem `T`
with proof `p` in the file, that is: `⟦p⟧ : ⟦T⟧` in Lean.

What that buys:

- **Heather's kernel leaves the trusted base of those theorems.** Whether
  the Rust kernel, its caches or its accelerations are right no longer
  matters to the truth of `⟦T⟧`. Neither does the elaborator, as always.
- **What remains trusted on Heather's side**: that `⟦T⟧` says what `T`
  says. That is the statement half of `crates/export` and
  `prelude/Hx.lean` (`Id` as a `Type`-valued inductive, `SEq`, `SEmpty` and
  `Squash` as structures over `Eq`, `False` and `Nonempty`, Σ and `Unit` as
  structures, `W`, `Vec` and `Fin` by recursion on `Nat`, each `Wf` instance
  as a native inductive). The proof half is untrusted: a wrong translation
  of a proof is a rejection.
- **A different theory agreed.** Lean's theory with its own universe
  discipline and inductive schemes is not Heather's, and the translation is
  not a syntactic copy. A theorem that survives it does not depend on an
  accident of Ψ.

What it does not buy:

- **Nothing about Ψ's rules.** It checks theorems one at a time. A rule of
  Ψ that is unsound but unused by the exported library is not exercised;
  one that is used shows up only if its translation fails to type-check.
- **Nothing outside the fragment**: layer-free, universe-monomorphic, no
  `M` codata (§6 of the design). The contextual modal layers, the part of
  Heather no other prover has, are not exportable to Lean at all. Compiler
  correctness theorems that live in the fragment are; whether the K0 root
  corpora are is the next thing to measure (§6).
- **Not more than the checker's own status.** The fast executable is
  unproved in its caches; the proved one is slow; both rest on the assumed
  normalisation and injectivity and on extraction.
- **`lean_admissible`.** The proved round trip for Lean input has a side
  condition on the file. The proved checker decides it and reports
  `Exported` and `Sweep` admissible; for `KernelModel` only the script's
  no-projection part is known (§4.2).
- **Not Rocq4All's theorems re-checked.** The binary run here was
  extracted from a build that skipped most proofs (§4.4). The verdicts are
  those of Rocq4All's program; that the program satisfies its theorems
  rests on their CI, not on this build.

### 4.4 Building the checker

The checker needs Rocq `master` (9.4+alpha) with OCaml 4.14, Stdlib,
Equations `main`, then `./configure.sh local` and the pipeline's extraction
(`make -C pipeline checker.exe`; `make fast-checker` for the fast one).
There is no opam in a Heather cloud session, so the toolchain came from
nixpkgs (OCaml 4.14, findlib, dune, zarith) and Rocq, Stdlib (which also
needs `rocq-community/micromega-plugin`) and Equations were built from
source: minutes. The checker took about six hours of wall-clock on 4 cores
and 15 GiB, about half of it lost to the first two findings below:

- **Rocq4All `2daecf4` needs a Rocq `master` from before 6 Nov 2026**, and
  says so nowhere (the README and CI say `master`/`dev`). Against the tip
  its quoting plugin does not compile; against 30 Nov and 27 Nov it fails
  on two later API changes, the last of them only at run time, well into
  the build (the plugin parses raw universe names, whose printing changed
  in rocq PR #22509). The combination that works is Rocq `4402a03e`
  (5 Nov), Stdlib `22fcaa2` (4 Nov), Equations `dd41505` (2 Nov). Each
  wrong guess cost about half an hour.
- **The proofs are most of the build, so they were skipped, and extraction
  needs a few of them back.** The extracted program needs the definitions;
  `rocq compile -vos` skips opaque proof bodies, and only the files the
  pipeline's extraction depends on were built: 184 of `pcuic` and 391 of
  `safechecker`, about an hour and a half at three jobs, peak 5 GiB.
  Extraction then failed with `Cannot access opaque delayed proof`: it
  reads the bodies of `Qed` definitions that carry computational content,
  and `pcuic/theories/PCUICAst.v` has five. That file and its one `pcuic`
  dependency had to be full `.vo` files, and everything compiled against
  the old one rebuilt (Rocq refuses the mix as "inconsistent
  assumptions"): eighty more minutes. One file of `export` has to be full
  too (a test quotes a constant whose proof lives in it). Deciding which
  files need full builds before the first one would halve the time.
- **Extraction and linking are short**: five minutes for `checker.exe`
  (674 extracted modules, none with a hole), two for `fast_checker.exe`.
  The repository's `make fast-checker` would have started the full,
  every-proof build; the pipeline's own makefile does not.
- **What this build checked.** Of the 739 Rocq4All files the binary
  depends on, 103 were compiled with their proofs (`utils`, `common`, the
  quoting plugin's theories, eight others) and 635 without: all of
  `safechecker`, 182 of 184 in `pcuic`, 45 of 46 in `export`. So the
  binary is the program Rocq4All's sources define, extracted by Rocq, and
  **its proofs of soundness and completeness were not re-checked here**. A
  published verdict should come from a build that checks them (their CI
  allows six hours), or say this.

The run itself: `checker.exe --lean FILE.ndjson`, with the stack limit
lifted, exit status 0 for ACCEPT, 1 for REJECT, 2 for DECLINED or a parse
error. `--bisect` names the first rejected declaration; `--explain`
compares an accepted Lean export with its read-back. Their `make test`
was not run.

---

## 5. What can be said in public

Claims should be the ones an adversarial reader can reproduce. In order of
strength, with what each needs:

1. *"Heather's small kernel is proved sound without assuming normalisation,
   from the bytes of the certificate to the exit code of the binary that
   checks it."* True today of the proved K0.5 program, with the gaps of
   `issues/k0-5-file-trust-boundary.md` between it and the file on disk.
   Rocq4All's table is the
   yardstick outsiders will use, so say it in those columns (§2), including
   the empty one: no completeness theorem, consistency within three universe
   levels.
2. *"The library's exported theorems are re-checked by Lean's kernel and by
   independent checkers of Lean's theory, including a verified one."* True
   to the extent of §4.2: Lean's kernel and nanoda on three files,
   Rocq4All's proved checker on two of them (the slice and the list
   closure, 945 Heather declarations), its fast executable on all three.
   Before saying "verified" in public, rerun on a build of Rocq4All that
   checks its proofs (§4.4), and say what their theorem assumes (§1.2).
   Give the counts, the fragment, the checker versions and the one
   command. Do not round "the list closure" up to "the library", or the
   fast executable up to "verified".
3. *"The production kernel is tested against a reference conversion and an
   independent kernel."* True; this is evidence, and should be called that.

Things to avoid: "verified kernel" without saying which of the four;
"consistent" without the level bound; any sentence that lets Rocq4All's
ACCEPT sound like a statement about Ψ. Rocq4All's own README is the model
for tone: the assumptions are in a footnote of the headline table.

An attack surface worth closing before advertising, because it is where a
hostile reader looks first: the statement translation of §4.3. A theorem
whose exported statement is weaker than its Heather statement would pass
every checker. The defence is readback (print `⟦T⟧` for each advertised
theorem and have a person read it), the negative controls the sweep already
has, and eventually the theorem of design §8.

---

## 6. Follow-up

Issues filed with this survey:

- [`export-ndjson-third-party-kernels`](../../issues/export-ndjson-third-party-kernels.md)
  (`heather-in-lean-coq`): make the NDJSON route a product. A root-driven
  export so the K0 corpora and the compiled-code theorems can be sent, the
  whole-library file, a matrix of checkers with pinned versions, statement
  readback for the advertised theorems.
- [`kernel-conversion-completeness`](../../issues/kernel-conversion-completeness.md)
  (`kernel`): §3.1. The transitivity and symmetry self-check over the
  library's own queries; the completeness statement for K0 relative to
  `Declarative`; "decides this rule" in the ledger.
- [`kernel-reference-conversion-mode`](../../issues/kernel-reference-conversion-mode.md)
  (`kernel`): §3.2, §3.4. The cache-key sentences, the registration check
  for accelerated operations, the reference-only gate mode.
- [`kernel-statement-review-ledger`](../../issues/kernel-statement-review-ledger.md)
  (`kernel`): §3.6, §3.7. A human-owned ledger of statements with its
  closure checks, and the `.k0` format defined by a printer with readback
  (Gap B2).

Logged on existing issues: the NDJSON exit on
[`heather-proof-export`](../../issues/heather-proof-export.md), and the
`SProp` `Acc` design as prior art on
[`squashed-termination-evidence`](../../issues/squashed-termination-evidence.md).
