# Roadmap: areas and their importance

Started 2026-10-20 from Minus's list of the project's core areas. This file
owns four things: **the list of areas**, **their priority**, **the milestones**
(and submilestones) that effort is allocated toward, and **the design
principles** that cut across areas. Everything else is owned by an issue or a
design doc, and this file links to it rather than restating it
(`issues/README.md`, rule 1).

**Priority is not a sequence.** The numbers say where effort goes when it has
to be split, not what must finish before what starts. The unit of work is a
milestone, or a submilestone of one: pick a milestone, fill it out, land it.
Because the areas are mostly disjoint in code, several of them can be worked
at once by separate agents (see [Parallel lanes](#parallel-lanes)). Minus
reviewed the first draft on 2026-10-20; changes since are in the log.

For the current sequence and cross-chat handoffs, see the
[Core queue](../work/README.md) or run `scripts/issue queue`. The queue
can change without changing the long-term priorities here.

## How the tracker uses this file

- Every open issue names its **area** in its frontmatter (`area: tactics`),
  and may name the **milestones** it serves (`milestone: [tac-in-heather]`).
  An area is the one place the issue's work lands; labels stay as free-form
  topics (`reals`, `omega`, `x86`) and can cross areas.
- `scripts/issue areas` prints the areas in priority order with their open and
  closed counts and each milestone's open issues, submilestones nested under
  their parent. `scripts/issue list --area
  A` / `--milestone M` filter; `scripts/issue tag <slug>… --area A
  [--milestone M,N]` retags without touching `updated:`. The web viewer's
  **Areas** tab shows the same order, with each area's direction and
  milestones.
- `scripts/plan-digest` renders this file's areas and milestones with each
  milestone's progress and last activity, every open issue as one line, and
  the last month of master, into `/mnt/project-files/plan/` (the project's
  shared folder) for readers without a checkout. It reads a commit
  (`--ref`, default `origin/master`), not the working tree, and is
  idempotent; `--fetch` refreshes first.
- `scripts/issue check` reads the two tables below. An unknown area or
  milestone in an issue is an error, and so is a submilestone whose parent
  is missing or belongs to another area; open issues with no area are one
  warning with a count.
- The tables are read by the script, between the HTML comment markers. Keep
  one row per line and the column order as it is.

### What the tiers mean

- **focus**: most rounds go here. A focus area that is blocked pulls work
  from an enabling area rather than waiting.
- **steady**: worked on continuously, at a lower share, usually because a
  focus area is a customer.
- **next**: starts once a named milestone lands. Until then it gets design
  notes and a survey, not implementation.
- **horizon**: tracked so its needs shape decisions now. No rounds yet.
- **enabling**: the language, kernel and tooling everything else stands on.
  Not prioritised against the directions. Its work is pulled by a
  direction's milestone or blocker, and it also invests ahead of demand: an
  issue labelled `wanted` (one two or more directions will clearly need, or
  that Minus asks for) may be worked with no puller, built at its proper
  general design rather than the slice one customer needs. A round hurt by
  a weak foundation says so in that foundation's issue rather than working
  around it silently ([how we work](agent-policy.md)).

## Areas

<!-- areas -->
| priority | area | tier | name | direction |
|---|---|---|---|---|
| 1 | `heather-in-heather` | focus | Heather in Heather | Write real programs, compile them natively with proofs, and move the compiler's logic out of Rust into Heather, toward dogfooded optimisation passes. |
| 2 | `tactics` | focus | Tactics | Anything systematic is closed by some tactic: cheap specialised tactics, a few high-value general ones, and tactics written in Heather. |
| 3 | `interaction-trees` | focus | Interaction trees | Reason about effectful programs intuitively: interaction trees over container events, meeting the native program logic. |
| 4 | `mathematics` | steady | Mathematics | Fundamental classes and APIs first, then reals, floating point, and the fields Minus cares about (asymptotics, measure, locales, combinatorics), all designed constructive-first. |
| 5 | `heather-in-lean-coq` | next | Heather in Lean/Coq | Translate Heather proofs and their dependencies into Lean or Coq so they can be checked outside Heather, and so Heather can show it is trustworthy. |
| 6 | `machine-learning` | next | Machine learning | Bring Minus's Lean ML formalization (Wick) into Heather, improved, as a target for both the mathematical and the programming tooling. |
| 7 | `gpu` | horizon | GPU | A Triton-like kernel language, proved correct and efficient against a GPU model, reusing the floating point, numerics and ML proofs. |
| 8 | `rust-in-heather` | horizon | Rust in Heather | Translate Rust code into Heather to prove properties about it. |
| 9 | `lean-in-heather` | horizon | Lean in Heather | An autotranslator from Lean to Heather over a formal model of Lean, so Lean proofs can be cited (not a first-class Lean or mathlib port). |
| — | `language` | enabling | Language and elaborator | The surface language and its elaborator: syntax, inference, classes, inductives, modules, diagnostics, lints, editors. |
| — | `kernel` | enabling | Kernel and type theory | The kernel, its type theory (DeLaM and extensions), the metatheory, and checking cost. |
| — | `infrastructure` | enabling | Infrastructure | The test suite, caches and module images, performance measurement, and the CLI around them. |
<!-- /areas -->

## Milestones

A milestone is a usable result, stated so that someone can tell when it has
happened. A **submilestone** names its parent in the last column: it is a
piece of the parent small enough for one round or one agent, and the parent
is done when its own "done when" holds (normally, once its submilestones
have landed). Add submilestones when a milestone is picked up and its pieces
become clear; not every milestone needs them up front. Issues serve one
through `milestone:`; the list of issues is `scripts/issue list --milestone
<id>`, not a copy here.

<!-- milestones -->
| milestone | area | status | done when | parent |
|---|---|---|---|---|
| `native-compiler` | heather-in-heather | open | An ordinary Heather function, exported to C, becomes a file whose exact bytes are proved to do what the function says on the x86 model (`docs/native/compiler-design.md` §4). Its submilestones are parts A to H of that document's §16. |  |
| `nc-machine` | heather-in-heather | done | Part A. Hand-written `memchr` and `memcpy` are short proofs against the full x86 model, through views of one thread. | native-compiler |
| `nc-reader` | heather-in-heather | open | Part B. The library's own list, string and number functions are read into the compiler's language by `by read`, with no proof by hand. | native-compiler |
| `nc-optimizer` | heather-in-heather | open | Part C. On the test programs the optimizer finds everything that `gcc -O2` does without vectors, and a rule in a user's file works. | native-compiler |
| `nc-way-down` | heather-in-heather | open | Part D. Every program from part B compiles to an object file, with no way to fail, and choices follow the processor model. | native-compiler |
| `nc-ownership` | heather-in-heather | open | Part E. An in-place sort, a hash table and a growable buffer compile to code that changes memory in place, and their callers are checked. | native-compiler |
| `nc-numbers` | heather-in-heather | open | Part F. One generic routine at `u8`, `u64` and `Nat` is each as good as if written for it. | native-compiler |
| `nc-programs` | heather-in-heather | open | Part G. `wc` and `grep` are static programs, each with a theorem about `main`. | native-compiler |
| `nc-itself` | heather-in-heather | open | Part H. The compiler compiles the compiler. | native-compiler |
| `hih-foreign-code` | heather-in-heather | open | An object file that a C compiler made is read into the x86 model, and a theorem says what one of its functions returns and which memory it touches. The previous toolchain could do this for hand-picked loops (`docs/native/verified-drop-in-equivalence-design.md`). |  |
| `hih-program-logic` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: what a program does is now a theorem about the things it was lent, under `nc-programs`. Code that another compiler made is `hih-foreign-code`. |  |
| `hih-pl-source` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-programs`. | hih-program-logic |
| `hih-pl-first-program` | heather-in-heather | done | `tr` was built through the previous verified compiler with no per-program proof (2026-10-24). | hih-program-logic |
| `hih-tools` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: nine small GNU-compatible tools were built by `write-elf` and tested against GNU (2026-10-31). None can be built today. `nc-programs` brings them back. | hih-program-logic |
| `hih-memory` | heather-in-heather | open | A native program that asks for memory comes with a theorem that says how much it uses. |  |
| `hih-memory-model` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-machine` has regions of memory in the x86 model, and the facts about them that the compiler and its ownership checker share belong to `nc-ownership`. | hih-memory |
| `hih-alloc-metering` | heather-in-heather | open | The theorem about a compiled program states a bound on what it allocates, over a model of the platform that counts it. | hih-memory |
| `hih-first-alloc` | heather-in-heather | moved | Moved into `nh-heap` (2026-10-31), and with that into `nc-ownership` (2026-12-23). | hih-memory |
| `hih-passes` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-optimizer`. A pass is an ordinary Heather function whose result carries its proof. |  |
| `hih-self` | heather-in-heather | open | A part of Heather itself, written in Heather, runs natively in daily use (`docs/kernel/k1-self-hosting-plan.md`). |  |
| `self-lexer` | heather-in-heather | open | Heather's own lexer (`lib/k1/syntax`) runs natively, and gives the same tokens as `crates/syntax-v2` on every file under `lib/`. | hih-self |
| `self-compiler` | heather-in-heather | open | `lib/k1` runs as a native program that checks all of `lib/k1` from source, and compiling it with itself gives the same declarations again (rung 2 of `docs/kernel/k1-self-hosting-plan.md`). | hih-self |
| `hih-native-heather` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `native-compiler`. There is one kind of `fn`, and no setups. |  |
| `nh-front` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-reader`. | hih-native-heather |
| `nh-procedures` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: reading calls and recursion is `nc-reader`, calls in machine code `nc-way-down`. | hih-native-heather |
| `nh-effects` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-programs`. | hih-native-heather |
| `nh-heap` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-ownership`, whose growable buffer needs memory first. | hih-native-heather |
| `nh-ownership` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-ownership`. | hih-native-heather |
| `nh-library` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: object files and what a caller may rely on are `nc-way-down`. | hih-native-heather |
| `hih-pl-spec` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-programs`. The trees for Linux's calls are ported (`lib/std/sys/os/linux`). | hih-native-heather |
| `hih-pl-wp` | heather-in-heather | moved | Moved on 2026-12-23, after the old compiler was removed: `nc-machine` and `hih-foreign-code`. | hih-native-heather |
| `hih-crypto` | heather-in-heather | open | Cryptographic primitives have a specification in Heather, compiled code proved to implement it, a constant-time theorem under a named leakage contract, and native runs against published vectors. |  |
| `crypto-hash` | heather-in-heather | open | SHA-2 is specified once for both word widths (`lib/std/crypto`, ported), its compress and streaming update compile to proved machine code that agrees with the specification, and Heather's cache can use it with every key unchanged. | hih-crypto |
| `hih-kernel-model` | heather-in-heather | open | A model of today's kernel, in Heather or in Lean (`lean/k1`), states the facts its shortcuts rely on and proves them. |  |
| `hih-km-probe` | heather-in-heather | done | About the previous kernel: the fold classifier's probe is sound. | hih-kernel-model |
| `hih-km-runs` | heather-in-heather | done | About the previous kernel: iterating an affine or synchronous fold class over a run is the unary fold. | hih-kernel-model |
| `tac-in-heather` | tactics | open | A user's file has a tactic written in Heather that reads a goal and closes it. Done on 2026-10-31 in the previous toolchain, reopened on 2026-12-23. Half of it works: a closed `Tac<Expr>` program with `register tactic` runs under `by`, asks for the types of the proofs it is given and picks the one that fits. It takes no parameters, and no file in `lib` has one. |  |
| `tac-host-interface` | tactics | open | Heather code can read a goal, build a checked term, and report failure with its search state. Reopened with its parent: the requests of `lib/std/tactic/core/requests.hthr` are answered, but they can't list the hypotheses, and a tactic that fails says only `Mismatch`. | tac-in-heather |
| `tac-first-port` | tactics | open | A tactic that the library uses is written in Heather, and `by` finds it by name. (`split_all` was the first one; it stays away by Minus's decision of 2026-12-23, since `match x { _ => t }` does its work.) | tac-in-heather |
| `tac-general` | tactics | open | `simp` and `grind` close the routine goals that otherwise need hand-written chains of equations, with lemmas they find themselves, and say where they got stuck. |  |
| `tac-arith` | tactics | open | Linear integer arithmetic is complete, and polynomial inequalities are found without hints. (`omega`, `ring` and `linarith` work, and `omega` still gives up on some true claims about integers; `nlinarith`, `positivity` and `intervals` were lost.) |  |
| `it-library` | interaction-trees | done | The container-event interaction-tree library exists: bind, iter, trace refinement, and the bridge to `converges`/`fuel_monotone`. |  |
| `it-function-fields` | interaction-trees | done | A surface inductive can have a recursive function-typed field (`Vis(c, k: Resp(c) -> Tree)`), lowered through W, with match and recursion over it. | it-library |
| `it-core` | interaction-trees | done | Events as containers, the fuel-cut tree, `bind`/`iter`/`mrec`, and the structural laws, with the definitional ones checked as such. | it-library |
| `it-refinement` | interaction-trees | done | Trace refinement and depth-indexed equivalence, with the bridge to `converges`/`fuel_monotone` and one handler into world threading. | it-library |
| `it-native` | interaction-trees | moved | Native programs refined interaction trees until 2026-12-21, when the old compiler was removed. A program's theorem is now part of `nc-programs`. Relating it to a tree is in `docs/language/outside-world-design.md` §9. |  |
| `it-coinductive` | interaction-trees | done | Interaction trees diverge for real: a coinductive tree over container events with `bind` and `iter`, `approx` into the finite tree, and bisimilarity and eutt as `M` instances, bridged to the finite library's `Same` (`docs/kernel/kernel-coinduction-design.md` §6). |  |
| `it-cotree` | interaction-trees | done | `CoTree<R>(E)` with `bind`, `map`, `translate` and fuel-free `iter`, its approximations as a `Program` (`spin` diverges with no fuel), and strong bisimilarity as indexed codata with reflexivity, symmetry, transitivity, the monad laws, a `bind` congruence and the bridge to `Same` (`docs/itrees/coitree-design.md`). | it-coinductive |
| `it-eutt` | interaction-trees | done | Equivalence up to taus on `CoTree` as indexed codata with drop counts: reflexivity, symmetry, transitivity, `CTau(t) ≈ t`, the monad laws, and equivalent trees giving programs that refine each other (`docs/itrees/coitree-design.md` §7). | it-coinductive |
| `it-program-bridge` | interaction-trees | done | The fuel-free loop over a finite body and `Program::iter` refine each other, as do `program(bind(t, h))` and `Program::bind` of the programs; finite trees embed with exactly their traces (`docs/itrees/coitree-design.md` §8). | it-coinductive |
| `it-codata` | interaction-trees | open | A surface `codata` declaration lowers onto the kernel's `M`, with constructors, `match` through `out`, and guarded corecursive functions compiled into one `corec` (`docs/inductives/codata-elaborator-design.md`). Done in the previous toolchain, reopened on 2026-12-24: today `codata` silently declares a finite type. `coinductive`, by observations and `corec`, works. | it-coinductive |
| `it-world-loops` | interaction-trees | done | Loops over a world have a fuel-free meaning: a `Source`'s `Repeat` has a fuel-free meaning over `CoTree::iter`, bridged to the fuelled one by `iter_refines`; `Io::cat`, `tac`, `sort` and `write_all` take no `passes`; the cat agreements state `Eutt` through the coinductive `Io::Reads` (`docs/language/effects-capabilities-design.md` §4). |  |
| `math-classes` | mathematics | open | The algebra and order class hierarchy (semiring to ordered field, lattices) is settled, with a documented API that clients use without restating laws. |  |
| `math-reals` | mathematics | open | Reals have their completeness interfaces and basic analysis (sequences, limits, continuity) on top of the regular Cauchy reals. |  |
| `math-float` | mathematics | open | Binary floating point (formats as data, a relational rounding spec with one executable rounding, error bounds, arithmetic and the error-free transformations) is in `lib/std/float/`, proved over dyadics and transferable to any ordered field (`docs/library/floating-point-design.md`; rounds 1–5). |  |
| `float-values` | mathematics | done | Formats, finite floats and floats, `Dyadic` with its ring and order, value order as a `StrictOrder`, successor and predecessor, and the standard constants proved canonical by evaluation. | math-float |
| `float-rounding` | mathematics | done | `RoundsTo` for the five IEEE modes, one executable rounding on a dyadic plus sticky proved to satisfy it, its uniqueness, successor/predecessor with spacing, and the mode laws (landed, design §11–§12). | math-float |
| `float-error` | mathematics | done | The standard model (relative error at most `u` in the normal range), the subnormal absolute bound, `ulp`, and γ-composition (landed, design §13). | math-float |
| `float-arith` | mathematics | done | Add, sub, mul, fma, div, sqrt and format conversion, each with value, signed-zero and special-value theorems. | math-float |
| `float-eft` | mathematics | done | Sterbenz, Fast2Sum, TwoSum, TwoProduct, Veltkamp splitting, the recursive sum's bound and Kahan's compensated step are proved (landed, design §19; Kahan's whole-loop bound is `float-kahan-bound`). | math-float |
| `float-bits` | mathematics | open | Bit-level encode/decode with the round trip, the OCP storage formats, NaN payload policies and exception flags. Not needed for `math-float` to be done. | math-float |
| `float-reals` | mathematics | done | Rounding is stated at `CReal` through a transfer lemma to any ordered field: faithful rounding computes, and correct rounding computes from apartness from the breakpoints. Not needed for `math-float` to be done. | math-float |
| `float-transcendental` | mathematics | open | Correctly rounded `exp` and `log`, from a `CReal` series plus a Padé apartness proof. Not needed for `math-float` to be done. | math-float |
| `float-p3109` | mathematics | done | The IEEE P3109 low-precision formats are `Format`s of the float library: precision one, unsigned formats, one zero and one NaN, saturation as an operation parameter, round-to-odd and stochastic rounding, and the encoding's bijection with the bit patterns, checked against the standard's tables (`issues/float-p3109.md`). |  |
| `p3109-values` | mathematics | done | Every P3109 format is a `Format` (precision one included, signed or unsigned, finite or extended), with its maximum exponent derived from the reserved codes rather than tabulated, and `RoundsTo`'s nearest-even tie rule correct at precision one. | float-p3109 |
| `p3109-projection` | mathematics | done | P3109's projection (a rounding mode, round-to-odd and the stochastic modes' support included, then a saturation mode) is stated and computed, with its faithfulness, its agreement with rounding in range, and Fast2Sum's exact overflow error under saturation. | float-p3109 |
| `p3109-encoding` | mathematics | done | Every P3109 format's decode from `K`-bit patterns is a bijection onto `Float(F)`, proved once for all formats, and its values match the standard's tables by evaluation. | float-p3109 |
| `math-metatheory` | mathematics | open | A result from heather-coq (for example a small logical-relation proof) is restated and proved in Heather. |  |
| `math-specific-choice` | mathematics | open | A library convention, with inference behind it, for asking for the specific property instead of choice, with per-type instances that discharge it without an axiom. |  |
| `math-finite` | mathematics | open | A finite type is a class with enumeration, cardinality and quantifiers decided by evaluation; finite maps, multisets and big operators are stated over it; and a dot product over `Fin n` needs no local sum lemma. |  |
| `math-order-fixpoints` | mathematics | open | Galois connections, closure operators and checked post-fixpoints are a library that liveness and one domain over words instantiate, well-founded order combinators are cited by `decreases` clauses, and one order hierarchy serves carriers at `Type` and `Type<1>`. |  |
| `math-binding-syntax` | mathematics | open | A binding signature generates well-scoped terms whose renaming and substitution laws are proved once, with `kernel_model` and one reflected IR as instances, or a design note records why hand-rolled syntax stays (`issues/generic-binding-syntax.md`). |  |
| `math-number-theory` | mathematics | open | `gcd` through the Chinese remainder theorem, `ZMod(n)` as a ring (a field at a prime, words at `2^w`) and univariate polynomials with division are in the library, with one cryptographic field's arithmetic and exact division by a constant stated over them. |  |
| `math-formal-languages` | mathematics | open | Regular languages have a denotation, derivatives and a DFA proved once, cited by the regex compiler; Kleene algebra with tests has its relational model, and one control-flow rewrite over `StructuredRegion` is proved by an equation in it. |  |
| `export-fragment` | heather-in-lean-coq | open | A closed fragment of the library (Nat and List lemmas) is translated to Coq or Lean and rechecked there. The exporter of the previous toolchain did this for most of the library and was removed with it. |  |
| `ml-survey` | machine-learning | done | Wick is surveyed: what transfers, what must be redone better, and the mathematics and tooling it needs from Heather. |  |
| `ml-layers` | machine-learning | open | A layer grammar (linear, pointwise activation, compose, fork, residual) over computed shapes, with reverse mode defined once and proved against the formal derivative on polynomial layers, and a two-layer network that evaluates at `Rat` (`docs/surveys/wick-survey.md` §6). |  |
| `ml-float-forward` | machine-learning | open | One small network's forward pass runs at `Float(F)` and at `Rat`/`CReal`, with a composed error theorem between them, using `float-error`. |  |
| `ml-descent` | machine-learning | open | Deterministic gradient descent converges on an L-smooth, strongly convex (or PL) objective over an ordered field, with one concrete known-answer instance proved by evaluation. |  |
| `ml-gaussian-states` | machine-learning | open | Gaussian states on a polynomial algebra, Wick's theorem by perfect matchings, and cumulants by Möbius inversion on the partition lattice. |  |
| `gpu-model` | gpu | open | A design note fixes the GPU execution model and the kernel-language level (tile IR, Triton-like) to prove against, with what it needs from the other areas. |  |
| `rust-design` | rust-in-heather | open | A design note fixes the Rust subset, the semantics source (MIR or surface), and what the translation needs from `hih-memory` and `it-library`. |  |
| `lean-fragment` | lean-in-heather | open | A design note says which fragment of Lean translates into Heather and how impredicative `Prop` is handled. |  |
| `lang-sequencing` | language | open | Blocks bind over any carrier with a `bind`, and pure functions have `let mut`, `:=`, `for`, `while` and early exit, each with equations to prove things by. Everything works today except early exit: `break`, and `return` before the last expression. |  |
| `lang-proof-modularity` | language | open | Proofs compose against interfaces: interface definitions, lemma registries that automation reads, invariant and contract rules for loops and calls, and large proofs that keep their sharing, each retiring rules from `docs/proof-patterns.md`. |  |
<!-- /milestones -->

## Why these priorities

Three things decided them: what Minus said leads, what unblocks the most
other areas, and what is ready to be worked on now.

1. **Heather in Heather leads** because it is the project's stated goal (fast,
   broad, certified native code) and because it compounds: once passes are
   written in Heather, every later optimisation is dogfooded. It also
   decides what "a program" means for interaction trees, Rust and GPU.
2. **Tactics are second** because they interweave with everything: they
   make writing complex code, not only proofs, faster and nicer, and with
   generated code a specialised tactic is cheap (see
   [Design principles](#design-principles)). The step that matters most is *writing tactics in
   Heather* (`tac-in-heather`). The move to K1 undid it, so it is open again.
3. **Interaction trees are focus** because the old native program logic was
   to be stated so that ITree refinement comes out as a lemma. That reason is
   gone: since 2026-12-22 a program is lent *things*, and trees are one way to
   compare programs (`docs/language/outside-world-design.md` §2). Whether the
   area stays a focus is a question to Minus in the
   [tracker review](infrastructure/issue-review-2026-12.md).
4. **Mathematics is steady**, not focus: it runs all the time and is the
   main customer of tactics, but most of its fields are worth more after the
   class hierarchy settles. Floating point is ranked early inside it,
   because GPU and ML both need it and Minus already has a Lean version.
5. **Constructive mathematics is not an area** but a design principle across
   mathematics (see [Design principles](#design-principles)). Its one concrete
   milestone, `math-specific-choice`, lives in mathematics.
6. **Heather in Lean/Coq comes before the other translations** because what
   Heather wants to show is that it is trustworthy, more than it needs to
   import other systems' logic. Exporting is also the easy direction: Heather
   is predicative and has no K, so a layer-free proof asks less of its target
   than Lean or Coq provide.
7. **ML is next, GPU after it.** ML needs mathematics (linear algebra,
   analysis, probability) and floating point, and a survey can start now.
   GPU needs those *and* a mature native story.
8. **Rust in Heather and Lean in Heather are horizon.** Rust needs a memory
   model and rules for ownership (`nc-machine`, `nc-ownership`). Lean import meets impredicative `Prop`, which a predicative
   Heather cannot host directly, so its first step is the design note
   (`lean-fragment`), not code.

## The areas

> **Note (2026-12-23):** On 2026-12-21 the project moved to a new kernel and
> elaborator (K1), and the old toolchain, much of the library and all its tests
> were deleted. "Where it stands" below describes today. The
> [tracker review](infrastructure/issue-review-2026-12.md) lists what was lost.
> The earlier text is in `git show legacy-final-2026-12:docs/roadmap.md`.

### Heather in Heather (`heather-in-heather`)

**Goal.** Heather should give a good programming-language experience, have
lots of optimisation passes, and stop putting logic in Rust where Heather can
hold it. Parts of Heather itself are reimplemented in Heather so that
specific optimisations are dogfooded. That needs more data-structure work,
and above all a way to track allocations.

**Where it stands.** The [compiler's design](native/compiler-design.md) owns
the details.
- A function that `by read` accepts becomes x86-64 bytes, with a theorem that
  calling them gives what the function gives. Of 69 example routines, 57
  compile. The compiler is written in Heather and the kernel runs it.
- The model of the processor is a port of Rattle's (`lib/x86`), much more
  complete than the old one, and compared with recorded runs of real processors.
- `heather build` writes an object file with a proof, for one function on words
  and buffers, and C can link it (`lib/native/object`).
- Not there yet: calls, tables of constants, memory from the
  system, the check that callers respect in-place changes, and programs with a
  `main`. The old compiler had all of these.
- Functions on `Nat`, and `heather run`, still go through C, without a proof. Minus
  decided on 2026-12-23 that this goes away
  ([the steps](../issues/no-c-in-the-build.md)).
- Heather's own front end and checker exist in Heather (`lib/k1`) and agree
  with the Rust ones on five library files. Only the kernel can run them.

**Milestones.** `native-compiler` follows the parts A to H of the design (§16):
`nc-machine` is done, `nc-reader`, `nc-optimizer` and `nc-way-down` can go on
side by side, `nc-ownership`, `nc-numbers` and `nc-programs` follow the reader,
and `nc-itself` comes last. `hih-foreign-code` is the other half of replacing a
Linux library routine: a proof about bytes that Heather didn't make. It needs
only the model. `hih-memory` waits for `nc-ownership`. `hih-self` runs `lib/k1`
natively. `hih-crypto` and `crypto-hash` are customers: SHA-256
is one of the six programs that judge the compiler. `hih-kernel-model` is
independent of all of them ([kernel-model](../issues/kernel-model.md)). The
`hih-*` and `nh-*` milestones of the old compiler say where their work went.

### Tactics (`tactics`)

**Goal.** Anything systematic should be solved by some tactic. That means
more varied tactics: specialised ones are cheap with generated code, and a
few general-purpose ones are worth real design.

**Where it stands.** These work: `omega` (`Nat` and `Int`, with
counterexamples), `ring`, `linarith`, `bv_decide` for words, `grind`
(congruence, cases, named lemmas), `rw`, `calc`, `decide`, `ground` and a small
`simp`. They are written in Rust (`crates/k1-tactics`, `crates/k1-omega`) and
the kernel checks each result. Many others were lost in the move, among
them conditional `simp`, `cases h`, `split_all`, `induct`, `positivity`,
`nlinarith`, `mono` and `intervals`. The issues labelled `lost-in-cutover` in
this area have them.

**Blockers.** A tactic in Heather can do little: it runs (`register tactic`,
`lib/std/tactic/core`), but it has no parameters, doesn't see the hypotheses
and can't say why it failed
([host-elaboration-interface](../issues/host-elaboration-interface.md)). So
each tactic that comes back is more Rust, unless this is settled first. `grind`
instantiates only lemmas that are named
([grind-port](../issues/grind-port.md)).

**Milestones.** `tac-in-heather` (submilestones `tac-host-interface`,
`tac-first-port`), open again, `tac-general`, and `tac-arith` as arithmetic
clients need it.

### Interaction trees (`interaction-trees`)

**Goal.** Work with programs intuitively. heather-coq has evidence that
interaction trees will work. What is missing is more design, integration
with Heather, and the library itself.

**Where it stands.** The library is ported (`lib/std/codata`): finite trees over
container events with `bind`, `iter` and traces, and infinite ones with
equivalence up to silent steps and the bridge to fuelled programs. Trees for
Linux's calls are in `lib/std/sys/os/linux`. `docs/itrees` has the designs. No
native program refers to them any more. The design for programs
(`docs/language/outside-world-design.md`) gives a program things instead of a
tree, and uses trees to compare all programs of a kind and, as a coinductive
list of states, for loops without an end.

**Milestones.** All are done or moved. The next one depends on the answer to
the question under [Why these priorities](#why-these-priorities), and on how
loops without an end compose (question 1 in §19 of the
[compiler's design](native/compiler-design.md)).

### Mathematics (`mathematics`)

**Goal.** Mathematics good enough to duplicate the heather-coq work in
Heather (keeping heather-coq outside it is still valuable), and to make
floating point proofs easy. Beyond that: reals in depth, Minus's own interest
in asymptotics, perturbation theory and transseries as a stronger basis than
filters or undergraduate calculus, combinatorics with the typing made
reasonable, measure and probability theory, locale theory, decidability,
and good fundamental classes and APIs, with custom language extension points
where a part is important enough.

**Where it stands.** In `lib/std`: `Nat`, `Int` and `Rat`; algebra from
monoids to ordered fields, with finite sums; Cauchy reals with completeness,
`exp` and `log`; continuity, derivatives, integrals and both directions of the
fundamental theorem (`lib/std/analysis`); floating point with rounding, error
bounds and elementary functions (`lib/std/float`); orders, lattices and fixed
points; categories; frames, locales and the real line as a locale
(`lib/std/topology`). A good part of the older theorems wasn't ported, most of
all about words, data structures and algebra. Nothing yet for measure,
probability, number theory beyond `div` and `mod`, combinatorics or asymptotics.
Designs: [analysis foundations](library/analysis-foundations-design.md),
[floating point](library/floating-point-design.md),
[locales](library/frame-locale-design.md) and
[the localic reals](library/localic-reals-design.md).

**Order inside the area (proposal).** (1) Classes and APIs (`math-classes`),
because every field after it states itself in them. (2) Reals and floating
point (`math-reals`, `math-float`:
[floating-point-formalization](../issues/floating-point-formalization.md)). (3) Decidability and combinatorics, the
fields where tactics pay most. (4) Measure and probability, which ML needs.
Locales come in here too, since valuations on locales are one constructive
road to measure. (5) Asymptotics and transseries, on the reals and orders.
(6) The metatheory needed to restate heather-coq (`math-metatheory`):
syntax with binders, substitution lemmas, logical relations. Today's kernel has
indexed and mutual inductive types directly (`docs/kernel/k1-spec.md`).

**Constructive design** (a principle across this area, see
[Design principles](#design-principles)). The kernel is predicative and has no axioms by default
(axioms are explicit, with provenance: `docs/kernel/axiom-provenance-design.md`).
The reals are constructive, with apartness and a Bishop bridge. The pieces
the principle needs already exist in some form: assumption scopes and
profiles ([implicit-logical-assumptions](../issues/implicit-logical-assumptions.md)),
searched evidence (`docs/library/positivity-evidence-design.md`), and `Decide`
instances. What is missing is the convention that ties them together
([default-inhabited-nonempty](../issues/default-inhabited-nonempty.md),
[apartness-structures](../issues/apartness-structures.md),
[real-number-foundation](../issues/real-number-foundation.md)), which is the
milestone `math-specific-choice`.

### Heather in Lean/Coq (`heather-in-lean-coq`)

**Goal.** Translate Heather proofs and their dependencies into Lean or Coq so
they can be verified outside Heather. The foundations differ, but much of
the difference is in how things are done, or can be handled by replacing
equality with another symbol. Proving which fragment can be trusted across
the two is further off and needs more mathematical maturity in Heather.

Export is wanted more than import: it is how Heather shows it can be
trusted.

**Where it stands.** The previous toolchain exported most library theorems to
Lean, and that exporter was removed with it
(`docs/library/export-fragment-design.md` §7 has its results). Today
`heather wire` writes a file as kernel declarations, which two kernels in this
repository can replay, and nothing translates them. `lean/k1` has the rules of
the new kernel in Lean, with models. That shows the rules are consistent and
isn't an export. The new kernel's language is smaller and closer to Lean's, so
a new exporter should be simpler.

**Milestone.** `export-fragment`
([heather-proof-export](../issues/heather-proof-export.md)).

### Machine learning (`machine-learning`)

**Goal.** Look over Wick, Minus's Lean project that formalizes a good amount
of machine learning, and bring it into Heather. It needs work to become
fundamentally better, and it is a good target for both mathematical and
programming tooling.

**Where it stands.** Wick is surveyed (`docs/surveys/wick-survey.md`): what
transfers, what to redo (models as programs at `Rat`/`CReal`/`Float`,
canonical structure computed rather than searched, algebra before measure),
and what it needs, with follow-up issues. Nothing is implemented yet. It
depends on `math-classes`, `math-reals`, `math-float`, finite linear algebra,
and later on measure and probability.

**Milestones.** `ml-survey` (done, [wick-survey](../issues/wick-survey.md)).
`ml-layers` ([ml-tensor-shapes](../issues/ml-tensor-shapes.md),
[ml-layers-reverse-mode](../issues/ml-layers-reverse-mode.md)) is the
recommended first round, after finite big operators and the start of
[finite-linear-algebra](../issues/finite-linear-algebra.md). Then
`ml-float-forward` ([ml-scalar-refinement](../issues/ml-scalar-refinement.md)),
`ml-descent` ([ml-deterministic-descent](../issues/ml-deterministic-descent.md))
and `ml-gaussian-states` ([ml-gaussian-states](../issues/ml-gaussian-states.md)),
which is independent of the others and can run in the mathematics lane once
[set-partition-combinatorics](../issues/set-partition-combinatorics.md) exists.

### GPU (`gpu`)

**Goal.** Design or adapt a Triton-like setup (or something better) whose
kernels are proved correct and efficient against a model of the GPU, as is
being done for CPU code. That brings the floating point formalization,
numerics proofs and ML proofs to automated proofs of kernel accuracy and to
optimisation.

**Where it stands.** Nothing yet. It needs a model of a GPU, as `lib/x86` is one
of a processor, `math-float`, and the ML mathematics.

**Milestone.** `gpu-model`
([gpu-kernel-model-design](../issues/gpu-kernel-model-design.md)).

### Rust in Heather (`rust-in-heather`)

**Goal.** Translate Rust code into Heather to prove properties about it.

**Where it stands.** Nothing yet. Prior art to read before designing:
functional translations such as Aeneas (Rust to Lean through MIR), and
separation-logic approaches. It needs the
rules of `nc-ownership`.

**Milestone.** `rust-design`
([rust-translation-design](../issues/rust-translation-design.md)).

### Lean in Heather (`lean-in-heather`)

**Goal.** Eventually, an autotranslator from Lean to Heather (and possibly
back) over a formal model of Lean, in the style of the recent con-leche
work, so that Lean proofs can be used. It is not first-class Lean support
and not a mathlib import. The point is that Heather can say it is a
high-value language.

**Where it stands.** Nothing yet. The foundational gap is impredicative,
definitionally proof-irrelevant `Prop` against Heather's predicative kernel.
Which fragment translates, and through what model, is the first question.

**Milestone.** `lean-fragment`
([lean-translation-fragment](../issues/lean-translation-fragment.md)).

### Enabling areas (`language`, `kernel`, `infrastructure`)

Most open issues live here: the elaborator, surface syntax, classes,
inductives, diagnostics and lints (`language`); the kernel, its models,
metatheory and conversion cost (`kernel`); the test suite, caches, editors, the
web page and perf tooling (`infrastructure`). They keep their own roadmap
issues ([frontend-roadmap](../issues/frontend-roadmap.md),
[lint-roadmap](../issues/lint-roadmap.md),
[perf-dashboard](../issues/perf-dashboard.md)). When a direction's milestone
needs one of their issues, the issue names that milestone. That is how an
enabling issue shows it has a puller. Work with no puller yet is still
legitimate when it is `wanted` ([foundations first](agent-policy.md)); milestones of
the enabling areas' own, judged by what they unlock, are proposed in
[enabling-area-directions](../issues/enabling-area-directions.md).

`language` has two milestones of its own, both pulled by
`native-compiler` and the tactics: `lang-sequencing`, one sequencing surface for any carrier and for
pure imperative code, and `lang-proof-modularity`, proofs that compose
against interfaces rather than code.

## Design principles

These are not areas. They shape decisions in every area, and a design doc
or review should say how it meets them.

- **Constructive-first mathematics.** Much of the mathematics has to be
  designed with constructivity in mind from the start, not patched later. A
  statement takes the *specific* property it needs rather than assuming
  choice or excluded middle. Choice could always supply that property, but
  specific types supply it without choice (a decidable equality, a located
  real, a finite enumeration). Apartness and located structures come first
  where the classical theory would use plain inequality. Axioms stay
  explicit (`docs/kernel/axiom-provenance-design.md`).
- **Tactics everywhere.** Anything systematic should end up closed by a
  tactic, in programs as much as in proofs. When a round writes the same
  shape of proof or code by hand a third time, it files a `tactics` issue
  naming the milestone it was working on, so the tactic's customer is
  recorded with it.
- **Logic in Heather, not Rust.** New compiler or elaborator logic goes into
  Heather when Heather can hold it. Rust stays the untrusted plumbing.

## Parallel lanes

Disjoint areas can be worked at once by separate agents. What decides
whether two rounds can run together is the code they touch, so each lane is
listed with its main footprint. Two rounds in different lanes rarely
conflict; two rounds in one lane should be sequenced or split by
submilestone.

| lane | main footprint |
|---|---|
| Native code (`heather-in-heather`) | `lib/native/`, `lib/x86/`, `docs/native/`. The parts of the design are separate folders or files, so several can go on at once |
| Heather in Heather's own language (`hih-self`) | `lib/k1/`, `crates/k1-corpus/tests/` |
| Tactics | `crates/k1-tactics/`, `crates/k1-omega/`, `crates/elab-v2-arena/src/tactics*`, `lib/std/tactic/` |
| Kernel model (`heather-in-heather`) | `lean/k1/`. It reads `crates/k1/` and `crates/k1-arena/` and doesn't change them |
| Interaction trees | `lib/std/codata/`, `lib/std/sys/os/linux/` |
| Mathematics | `lib/std/{num,algebra,order,analysis,float,topology,category}/` |
| Export, ML, GPU, Rust, Lean | new crates or scripts and design notes; nearly disjoint from everything |
| Kernel | `crates/k1/`, `crates/k1-arena/`, `crates/core-kernel/` |
| Language, infrastructure | `crates/syntax-v2/`, `crates/elab-v2-arena/` core, `crates/k1-derive/`, `crates/k1-modules/`, `crates/k1-cli/`, `scripts/`, `web/`, `editors/` |

Shared hotspots that every lane can touch, and where parallel rounds do
collide: the elaborator's core files, `lib/std/core`, the tables of names in
`crates/k1-tactics/src/names.rs`, `CLAUDE.md`, and this file's log. Issue files are one per issue and
merge cleanly. The suite's CPU rails are per process, so parallel agents on
separate machines do not slow each other's tests.

## Changing this file

- Changing an area's priority or tier is a decision Minus makes. Record it
  as a one-line entry in the log below, with the reason.
- A new area needs a row, a section, at least one milestone, and a lane.
- A submilestone is added when its parent is picked up; give it a "done
  when" a single round can meet.
- When a milestone lands, set its status to `done`, link the PR in the log,
  and leave the row so the history stays readable.

## Log

- 2026-10-20: Areas, tiers and milestones proposed from Minus's list. The open
  issues were tagged by area, and milestones were set only where an issue
  clearly serves one. Closed issues are left untagged.
- 2026-10-20: Minus's review. Priority guides allocation and is not a
  sequence; milestones gain submilestones; parallel lanes added, since
  disjoint areas can run on separate agents at once. Constructive mathematics
  stops being an area and becomes a design principle across mathematics
  (`cons-specific-choice` becomes `math-specific-choice`). Tactics are noted
  as cross-cutting, for code as well as proofs. Function-typed fields are
  interaction-tree work (`it-function-fields`). Export is wanted for showing
  trustworthiness, more than import.
- 2026-10-20: `math-float` scoped to rounds 1–5 of `docs/library/floating-point-design.md` after Minus's review of the design. Its submilestones are `float-values` through `float-eft`, plus `float-bits`, `float-reals` and `float-transcendental`, which do not block it.
- 2026-10-21: Minus's review of the program logic design: native code is
  rebuilt on interaction trees as a compiler proved correct once, after the
  tree library; the hand-proved process stack burns first.
  `hih-program-logic`'s "done when" is restated to match and its
  submilestones are `hih-pl-*` (`docs/native/native-program-logic-design.md`).
- 2026-10-21: `it-core` (PR #94) and `it-refinement` landed, so `it-library` is
  done. `it-refinement`'s depth-indexed equivalence is carried by the
  structural `ITree::Same` plus refinement across the fuel family
  (`docs/itrees/itree-refinement-round.md`), not by a relation of its own.
- 2026-10-21: `ml-survey` done (`docs/surveys/wick-survey.md`). Its proposed ML
  milestones wait for Minus's review before they are added here.
- 2026-10-22: Minus adopted the survey's four ML milestones (`ml-layers`,
  `ml-float-forward`, `ml-descent`, `ml-gaussian-states`) as proposed in
  `docs/surveys/wick-survey.md` §6; the follow-up issues are tagged with them.
- 2026-10-21: `float-values` marked done: round 1 (PR #85) and round 2's
  successor/predecessor (PR #95) cover its "done when"
  (`docs/library/floating-point-design.md` §10, §12).
- 2026-10-21: Minus's answers on the native rebuild
  (`docs/native/native-program-logic-design.md` §10): the ideal version from the
  beginning (abstract read sizes in S1), kernel evaluation of the compiler
  first with native speed later, a uniqueness-threaded surface that denotes
  trees, and a kernel round for coinductive types planned now rather than
  waiting for a customer (`issues/kernel-coinductive-types.md`, area
  `kernel`). The source's shape (S3) stays open.
- 2026-10-22: `it-coinductive` added for the coinductive tree library on the
  kernel's `M` (PR #111), with `it-codata` (the elaborator's `codata`
  surface) as its first submilestone, done on this round's PR.
- 2026-10-22: `M` got codes on the same PR (`docs/kernel/kernel-m-codes-design.md`),
  so codata declarations sit at layer c with everything else.
- 2026-10-22: indexed codata (`docs/inductives/codata-indexed-design.md`), the index
  read by observation; `SBisim`'s reflexivity, symmetry and transitivity are
  corecursive functions. The library is next under `it-coinductive`.
- 2026-10-22: `it-cotree` added and done: the coinductive tree library with
  strong bisimilarity (`lib/std/itree/coitree.hthr`), after codata signatures got
  names of their own (`docs/inductives/codata-named-signature-design.md`). eutt and the
  bridge to the fuelled programs remain (`issues/coitree-eutt.md`,
  `issues/coitree-program-bridge.md`).
- 2026-10-22: `it-eutt` added and done (`lib/std/itree/coitree_eutt.hthr`), with
  bisimilar and eutt-related trees refining each other as programs. The
  `iter` half of the program bridge stays open
  (`issues/coitree-program-bridge.md`). Simulation between finite trees over
  different events, with the loop rule `cat` needs, landed in the same round
  under `it-library` (`docs/itrees/itree-simulation-design.md`).
- 2026-10-24: `it-program-bridge` added and done
  (`lib/std/itree/coitree_bridge.hthr`): the coinductive loop and `bind`
  against the fuelled programs, both directions, closing
  `issues/coitree-program-bridge.md`.
- 2026-10-24: `hih-kernel-model` proposed, with `hih-km-probe` done and
  `hih-km-runs` next, for Minus's review. Minus asked for a Heather-in-Heather
  step as the way to let optimisations of the core be proven rather than
  checked nightly (`docs/infrastructure/testing-architecture-design.md` §5), and none of the
  area's milestones modelled the kernel. The first round proves the fold
  classifier's probe argument (`docs/kernel/kernel-model-design.md`).
- 2026-10-24: `hih-km-runs` done (`lib/kernel_model/kernel_runs.hthr`): the
  affine and synchronous run folds join the unary fold in the model with
  pairs, projections and runs (`docs/kernel/kernel-model-design.md` §7).
- 2026-10-26: `hih-tools` added under `hih-program-logic`, at Minus's request
  to get from cat to real programs. It is the plan in
  `docs/native/native-real-programs-plan.md`: bytes, compile capacity, a program
  builder, then argv, `open`, data size and decimal I/O, then the tool suite.
- 2026-10-28: `hih-pl-first-program` marked done: `tr a-z A-Z` is built by
  `write-elf` through the verified compiler with no per-program proof
  (PR #210, `issues/native-source-bytes.md`), after B2 (PR #156).
- 2026-10-31: `tac-host-interface`, `tac-in-heather` and `it-native` marked
  done. The host interface reads goals, builds checked terms and reports
  failures with what it tried (rounds 1–2¾), and `split_all` has a Heather
  port that closes the Rust one's goals (`tac-first-port`). Every program
  `write-elf` builds gets `<s>_elf_runs`, `SimProgram` of the ELF
  against `src.denote(args)` (`Source::elf_runs`), and
  `sim_every_run` says a run that got a returning trace's answers produced
  exactly that trace's events. The claim holds at every fuel, so liveness is
  not stated. The host interface's remaining work
  (oracles, `Tac` on `ITree`, generator gaps) stays open in its issues
  without a milestone.
- 2026-10-31: Minus re-aimed the compiler work (`docs/native/compiler-milestones-proposal.md`, §8 records the decisions). `hih-tools` closes at nine tools as a regression corpus. `hih-native-heather` is added (`runtime fn` setups: `nh-front`, `nh-procedures`, `nh-effects`, `nh-heap`, `nh-ownership`), and `hih-first-alloc` moves into `nh-heap`. `hih-self` gets `self-lexer` and `self-compiler`. `language` gains `lang-sequencing` (binding over any carrier) and `lang-proof-modularity` (opt-in interface definitions). Ownership is the second setup by Minus's lean, to be confirmed when its round starts.
- 2026-10-31: `float-reals` marked done: `RoundsTo` and the error model's transfer stated once over any ordered field with a morphism from `Rat` (`RoundsToReal` its `CReal` reading), faithful rounding of an enclosed real that always ends, correct rounding from the grid gap (`docs/library/floating-point-design.md` §17–§18, issues/float-reals-ordered-field.md).
- 2026-11-01: `hih-pl-spec` and `hih-pl-wp` move from `hih-program-logic` to `hih-native-heather` (Minus, after the daily step-back review): with the compiler work re-aimed at `runtime fn` setups, they had no milestone pulling on them, and they are the Linux spec and the program logic that the setups' one-time soundness proofs (`nh-effects`, `nh-procedures`, `nh-heap`) are stated against. Their "done when" and their issues' milestone tags are unchanged; `hih-program-logic` keeps `hih-pl-source` and the done `hih-pl-first-program` and `hih-tools`.
- 2026-11-01: `it-coinductive` marked done: its submilestones had landed, and the last open issues under it closed on this round's PR (`Eutt::bind_cong`, issues/coitree-eutt-bind-cong.md; nested constructors above a corecursive call, `docs/inductives/codata-elaborator-design.md` §5.4). Indexed nesting and corecursion up to friendly functions are filed without a milestone (issues/codata-nested-guards-indexed.md, issues/codata-corecursion-up-to.md).
- 2026-11-02: Minus: the enabling tier stops waiting on a puller. Pulling
  alone had encouraged the minimal work a feature needed, and native code
  had to be burned for accumulating it. Enabling work now also invests
  ahead of demand (`wanted`), and a round hurt by a weak foundation files a
  dependency request instead of a silent workaround. Both, with what
  threads decide alone and what they ask, are in `docs/agent-policy.md`
  (rewritten on 2026-12-23).
- 2026-11-04: `it-world-loops` added (Minus asked for the thread): the customer half of the coinductive loop decision (`docs/language/effects-capabilities-design.md` §4, §7.5), after the loop lemma up to `Eutt` landed (#409). It serves `nh-effects` without being under it, since it is about what a tree means, not about the setup.
- 2026-11-04: `it-world-loops` marked done on the same round's PR: its one issue (issues/effectful-loops-without-passes.md) closed, with the bridge proved both ways (`Source::tree_co_refines`, `tree_co_refined`).
- 2026-11-10: `nh-library`, `hih-crypto` and `crypto-hash` added with `docs/native/native-lexer-crypto-roadmap.md` (Minus asked for the roadmap to a lexer linked directly and to cryptography that is verified and run). Both targets are libraries, not programs: `nh-library` is the exports-over-borrowed-memory work that had no milestone (`issues/native-library-exports-design.md`), and the linked lexer no longer waits on `nh-effects`. `self-lexer`'s done-when is left as written for Minus to move.
- 2026-11-10: first round toward `nh-library` and `crypto-hash` (`docs/native/native-lexer-crypto-roadmap.md` §10). Minus confirmed "linked directly" means linked into the binary, and named the numeral crate as a later linked target (`issues/numeral-linked.md`, under `nh-library`). In the tree: compiled functions linked into a Rust crate under a regeneration gate (`crates/linked`), the SHA-2 specification with "abc" proved at both widths, narrow widths in the verified lowering, and the word functions of SHA-512 and SHA-256 certified and proved against the specification. Neither milestone's done-when is met: both wait on arrays in the pure fragment and the export contract over caller-owned memory.
- 2026-11-10: second round, the lexer's lane (`docs/native/native-lexer-crypto-roadmap.md` §10). Heather's scanner is an automaton written in Heather (`lib/lang/lexer/lexer_scan.hthr`), every family of its states certified and linked, with the longest-match loop in Rust over it (`crates/linked/src/scanner.rs`) and as an evaluated specification (`lexer_tokens.hthr`). It gives the Rust lexer's kinds and spans on every Heather source in the repository. `self-lexer` is not met: the values, the compiled loop and the switch are open, and the automaton is twenty-three programs where it should be one (`issues/runtime-generator-program-size.md`, `issues/compile-x86-certificate-memory.md`). The read half of caller-owned memory is the next piece on this lane.
- 2026-11-10: third round, the limits the second recorded (`docs/native/native-lexer-crypto-roadmap.md` §10). The automaton is one program: `scan_step` is a `runtime fn` of two dozen functions, one certificate and one export. Linking cites facts each function published (`docs/native/runtime-fn-setups-design.md` §16.14), `compile-x86` reads and checks a function at a time, and the kernel compares a closed verdict's type in one run (`issues/type-conversion-one-sided-delta-steps.md`). A program's cost follows its largest function; a function is bounded by its emission statement (`issues/native-function-emission-one-statement.md`). `self-lexer` still wants the values, the compiled loop and the switch.
- 2026-11-10: fourth round, the emission limit (`docs/native/native-lexer-crypto-roadmap.md` §10). A function of a hundred comparisons certifies as one function (`issues/native-function-emission-one-statement.md`, closed): the kernel reads a counter written a successor at a time as the run it spells (`issues/succ-chain-numbers-fold-unary.md`), the lowering's register file is data, and the placement search keeps counted sets. The statement is still one conversion; emitting a region at a time is filed, not built (`issues/native-function-emission-in-parts.md`), and past a hundred comparisons the generator refuses first (`issues/runtime-generator-large-function-limits.md`). The read half of caller-owned memory is still the next piece on the lexer's lane.
- 2026-11-10: five mathematics milestones added after Minus accepted a ranking of foundational areas (asked for as general foundations that also serve native code and Heather-in-Heather): `math-finite`, `math-order-fixpoints`, `math-binding-syntax`, `math-number-theory`, `math-formal-languages`, each with first-round issues. The library is deep where a customer drove it (reals, floats, x86) and thin in the discrete mathematics programs and compilers are made of. Minus's decisions: analysis and locale work is not paused and is taken as it comes; the order hierarchy should be unified across universes, with language work if it needs it (`issues/order-hierarchy-across-universes.md`); generic binding syntax is welcome, with a design round first to find its problems. On tactics: `simp` first, tunable and wrappable, and a specialised variant of a tactic is acceptable where it is stronger for one domain (`issues/simp-tactic.md`).
- 2026-11-24: Minus re-aimed `nh-ownership`: ownership becomes the default `runtime fn` discipline (stated and guaranteed: refusal, never a silent copy), not a second setup, with stored references and shared mutation in scope together. The brief a design session starts from is `docs/language/ownership-design.md`; the milestone's done-when is left for that design to restate.
- 2026-11-25: Minus put the IEEE P3109 formats in scope after reading the FLoPS paper (`docs/papers/2602.15965v3.pdf`): `float-p3109` with submilestones `p3109-values`, `p3109-projection` and `p3109-encoding`; tracking issue `issues/float-p3109.md`. It does not block `math-float`.
- 2026-11-25: `p3109-values` done: `Format` has precision one and a reserved count, ties go to the even code, the overflow tie follows the largest float's parity, and `lib/std/num/float/p3109.hthr` builds every P3109 format, checked against the working group's value tables (`docs/library/float-p3109-design.md` §5).
- 2026-11-25: `p3109-projection` most of the way: saturation as a parameter, the unsigned projection, round to odd and the three stochastic variants (faithful), and Fast2Sum's exact overflow error landed (`docs/library/float-p3109-design.md` §6); open until round to odd and stochastic rounding go through the saturation modes and round to odd's exactness theorem lands.
- 2026-11-25: `p3109-projection` done: round to odd's exactness inside the range (`round_odd_even_exact`) and round to odd and the stochastic variants through the saturation modes (`project_odd`, `project_sr_a/b/c`) landed (`docs/library/float-p3109-design.md` §6). The double-rounding theorem is `issues/float-double-rounding.md`; stochastic rounding's expectations stay with `issues/float-stochastic-rounding.md`.
- 2026-11-25: `p3109-encoding` done, and with it `float-p3109`: `decode` is a bijection from the `2^K` codes onto the data for every P3109 format, and every code point of 19 formats matches the working group's value tables (`docs/library/float-p3109-design.md` §7). Residue: `issues/float-project-infinite-inputs.md`, `issues/float-double-rounding.md`, `issues/float-stochastic-rounding.md`; codes as `BitVec(K)` stay with `float-bits`.
- 2026-12-23: Brought up to date after the move to K1 (2026-12-21), with every open issue read ([the review](infrastructure/issue-review-2026-12.md)). Proposed, for Minus's review: `native-compiler` with `nc-machine` to `nc-itself`, which follow parts A to H of `docs/native/compiler-design.md` §16, and `hih-foreign-code` for proofs about another compiler's bytes. The old compiler's milestones (`hih-program-logic`, `hih-passes`, `hih-native-heather`, `nh-*` and others) are `moved` and say where. `hih-self` follows `docs/kernel/k1-self-hosting-plan.md`. `tac-in-heather` is open again, since its result was lost. The areas, their order and their tiers are unchanged.
