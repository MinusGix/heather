# Docs

Design docs, guides and surveys, one folder per area of `roadmap.md`. A doc
sits where the code it describes lives, not where its round was filed.

## Read first

These describe Heather as it is, or what is being built now. CLAUDE.md says when each one
applies. The test `the_links_of_current_documents_lead_somewhere` checks the links in each
document that this section links to.

- [The principles](../PRINCIPLES.md): one language to machine bytes, optimization that carries its proof, a small kernel, an honest account of what a binary rests on, and independent checks.
- [The trust base](trust-base.md): what you trust when Heather says "proved", in plain language. Update it whenever the kernels, their shortcuts or the build path change.
- [Questions for Minus](questions.md): what waits for a decision, and what to read for it.
- [Core queue](../work/README.md) for current requests, handoffs and decisions.
- [Roadmap](roadmap.md): the areas, their priority, the milestones.
- [Review of the issues, December 2026](infrastructure/issue-review-2026-12.md): what the change of kernels lost, and what to bring back first.
- [Codebase audit, December 2026](infrastructure/audit-2026-12-25.md): trust-boundary, vacuous-spec, elaborator, tactic, and stdlib findings starting from `7506415b3`.
- [Working side by side](infrastructure/parallel-work.md): which thread works where now, and in what order branches are merged.
- [How agents work here](agent-policy.md): what to do alone, what to ask, and what to review.
- [How Heather is tested](infrastructure/testing-architecture-design.md): the full run, the check of `master` and where its result is.
- [Checker scale and speed](performance-architecture.md): 100×–1000× data-design architecture across module storage, unified term stores, tactic DAG/unary guards, bytecode VM evaluation, elaborator simplification, and the fast `heather-k1-bench` scoreboard.

Kernels:

- [The kernel's rules](kernel/k1-spec.md) and [what is proved about them](kernel/k1-metatheory.md).
- [The fast kernel](kernel/k1-fast-kernel-design.md): design for lazy evaluation, real numbers and packed words in `k1-arena`, with the same rules as `k1`. All of it is built.
- [Review of the two K1 kernels](kernel/k1-review-2026-12.md), December 2026: what was found, which rules and checks have a test, what is left to look at, and how to run the checks again.

Compiler:

- [The native compiler](native/compiler-design.md) is the main reference for compilation to x86-64: the design in short, a section for each piece, the order of work and the open questions.
- [ELF object files and executables](native/elf-design.md): what the ELF64 formalization covers today (`lib/native/object`, `lib/native/executable`, `Standalone`), correctness gaps, features needed for compilation and foreign-code analysis, unifying `heather run` with `main`, loader portability, closing the Rust `.h`/I/O trust gaps, external test suites, and `k1` replay.
- [How a value is kept in machine words](native/representations-design.md): a proposal for libraries that choose another way, such as a null pointer for `None`.
- [Numbers in ℕ, kept in words](native/numbers-in-words.md): whether a function may use ℕ for its own places and counts, and what the compiler would do with them. Decided: we wait. One page.
- [Bit widths, machine words, and `ByWidth`](native/widths-design.md): the five layers separating width-free `ℕ`, arbitrary `BitVec(n)` with `Width::container(n)` lowering, hardware `Width`/`ByWidth`, `WordMode` (including 16/32/64-bit modes), and fixed `u64`.
- [Compilation in Heather](compilation-vision.md): the settled principles of native compilation.
- [Arithmetic mod a large prime](native/field-arithmetic-design.md): a proposal for `2^255 - 19` and `2^130 - 5` on limbs. The multiplication is proved.
- [How many instructions the machine code runs](native/counting-instructions-design.md): a plan for a theorem that takes a bound for operations to one for the bytes, with one example from start to end.
- [A model of the processor](native/processor-model-design.md): how the compiler can know whether a jump or a choice is faster, what a theorem about cycles would say, how far the model is from the processor, and where it is wrong.
- [ARM](native/arm-design.md): a proposal for where the model of the processor comes from, what of the compiler stays the same, and how to test without an ARM machine. One page.
- [Adopting Rattle's x86 model](native/rattle-x86-model-design.md) says why the compiler is proved against that machine model, and the order of work.
- [The x86 model in `lib/x86`](native/rattle-x86-port.md) lists what is translated, every difference from upstream, and how it is compared with Rattle's Lean model.
- [Instructions in the one-thread view](native/x86-instructions.md) lists what proofs about machine code can use, and how to add an instruction. [Vectors](native/x86-vectors.md) says how XMM and YMM registers look there.
- [From `Vec` to memory: the answer of the reader](native/push-to-memory-reader.md): what the way from `v.push(x)` to a block of memory needs in the reader, and four changes to the proposal.
- [Vectors in the source](native/vectors-in-the-source.md): how a loop over single bytes becomes one over 32 at a time, on x86-64 and on ARM. The library has the loops and their theorems, the compiler part is a proposal.
- [The race against C and Rust](../bench/README.md): how fast the compiled code is, why, and [what would help most](../bench/what-would-help.md). [The race for searching](../bench/search/README.md) is beside `rg` and `grep`.

Language:

- [Leaving out proofs that are in scope](language/proofs-from-scope-design.md): `K.half_pos` instead of `K.half_pos(hx)`, and `h: P := by omega` for a proof that a tactic finds at each call.
- [Numerals, powers, sums and `|x|` for any class](language/class-notation-design.md): `2 * x`, `x ^ n`, `∑ i < n, f(i)` and `|x| <= e`.
- [Working on goals](language/working-on-goals-design.md): `rw`, goals by name, `apply`, and one tactic for several goals.
- [Division](language/division-design.md): `x⁻¹`, `x / y`, and the tactic `positivity` that finds the proof they need.
- [Method calls, operators on functions, and bundles](language/calls-and-bundles-design.md): `hf.add(hg)`, `f * g`, and structs for arguments that travel together.
- [Programs and the outside world](language/outside-world-design.md) says how programs read, write, wait and run forever: they are lent things with `&mut`, without effects or an `Io` value. §13 shows the library for it, `std::world`, with `cat`, `wc` and `grep` proved down to Linux's calls.
- [Handles, state tokens, and resource linearity](language/handles-and-tokens-design.md): design analysis of Heather's Linux `Thing`/prophecy model, user-definable (erased and content-carrying) state tokens, token-owned handles vs. dynamic splitting/lifetimes, the inspectable-to-opaque handle spectrum, pinning, compiler-proved linearity outside K1, and the C/Rust FFI surface.
- [Ownership for the new compiler](language/ownership-k1-design.md): what a reference is, which ones may still be used, what one writes, the proof, and what we take from the old checker.
- [Operations on places](native/place-operations.md): what references add to the compiler's language. One page, for whoever works on the reader, the optimizer or machine code.
- [Running out of memory](native/ran-out.md), as a second way to return: what comes back, what a caller does, the two theorems, and what it costs. One page, for the same readers.
- [From `Vec` to memory](native/push-to-memory.md): `Vec` as library code on owned blocks, what the compiler has to know of a block, and what the reader, memory and ownership each do for it.
- [Memory](native/memory-design.md): who gives it, what happens when there is none left, what new memory holds, who gives it back, and why that needs no effects. [One page](native/program-memory.md) shows what happens at each `push`, with a memory that asks Linux, a fixed room, and an arena.

Proofs, library and tests:

- [The proof guide](proof-guide.md): how to write proofs today, with the tactics (read before writing proofs).
- [Tactics written in Heather](metaprogramming/tactics-in-heather-design.md): a tactic is a step or a solver, how the elaborator reads a goal for it, the order of work, and what 30 long proofs of the library need.
- [Proofs that follow the program](tactics/proofs-that-follow-the-program-design.md): facts that are carried through loops, compared in four ways on `cat`, `checksum`, binary search and union-find. And how Heather finds what a loop keeps.
- [Program and proof style](library/program-and-proof-style.md): how definitions, data and proofs about programs should read.
- [From ECMA-262 to proofs about JavaScript](library/javascript-design.md) follows a short-circuit rule from the specification to a checked rewrite, including how to correct a step and extend the model.
- [Proof and library anti-patterns](library/proof-anti-patterns.md): common failure modes in `lib/` today (what not to imitate) and fundamental data structures hiding behind ad-hoc helpers.
- [How much work a program does](library/cost-design.md): how a theorem speaks of comparisons, copies and rounds, and the mathematics for it in `lib/std/cost`. [Counting in a function that calls itself](library/counting-design.md) compares four ways to do that without writing the program twice.
- [`Index(xs)`](library/index-design.md): a place in a list as a value, what happens to it when the list changes, and where it helps.
- [Matrices](library/matrices-design.md): the function for proofs and the rows for programs, sizes in the type, and what the language lacks for them.
- [Searching text for a pattern](library/text-search-design.md): what `^`, `$` and `\b` mean, a table of bytes for any automaton, and a search with vector registers, with one theorem for all of them.
- [The parser of Heather in Heather](library/parser-in-heather-plan.md): a plan in three passes, one theorem for the tree, and how it lies in memory. The lexer is there.
- [What the surface is getting](library/surface-plan.md): the notation, tactics and names being brought back or improved, and where each stands.
- [The spelling pass](library/spelling-pass.md): the plan for writing all of `lib/` in the agreed spelling at once, and how to show that nothing else changed.
- [Testing generated terms](testing-generated-terms.md): the axes a test of generated terms varies.
- [Tests versus theorems](test-value-audit.md): when a claim is a Rust test and when a theorem.
- [Projects and packaging](infrastructure/projects-and-packaging-design.md): a project of your own, how the library is found, and what an installed copy is.

## About the toolchain before 19 December 2026

That toolchain is in the tag `legacy-final-2026-12`. The ideas in these documents may still
hold. The files, commands and numbers in them don't, and many of their links are dead. The
same is true of older documents that this page doesn't list.

- `how-heather-earns-trust.md`: what one trusted then.
- `kernel/type-theory-ledger.md` and `delam/`: the kernel before K1.
- `kernel/kernel-model-design.md`: the proofs about the evaluator's shortcuts, with an example.
- `kernel/k0-metatheory.md`: the remaining assumptions of K0's soundness, matched with proofs in Lean.
- `kernel/trust-and-bootstrap-status.md`: what was trusted from `K0` to the machine code of `K0.5`, and the gaps.
- `native/architecture.md`, `native/priorities.md` and `native/proving-the-compiler-design.md`: the compiler with `owned fn` and `bytes_level`, its order of work, and a proposal for proving that compiling succeeds.
- `tactics/architecture.md`: how the tactics were divided between Heather and Rust.
- `inductives/README.md`, `language/classes/README.md`, `language/matching-and-recursion.md` and `language/modules.md`: how the elaborator treated datatypes, classes, matching and modules.
- `proof-patterns.md` and `proof-ergonomics-priorities.md`: what cost the kernel and the elaborator time, and what hurt most in proofs.

## Folders

| Folder | What it holds |
| --- | --- |
| `kernel/` | Formers (sprop, `Wf`, `IWf`, `M`, coinduction), conversion and NbE, metatheory passes, the gate, kernel cost records |
| `inductives/` | How an inductive or codata declaration becomes kernel terms: the tier 0/1/2 and indexed lowerings, codata, mutual families, type codes |
| `elaborator/` | Elaborator internals: unifier, intros and applications typed by their head, instance identity, the attribution records behind its costs, the info tree editors read (`info-tree-design.md`). **Start with `small-elaborator-design.md`**: what a surface form must bring, and how goals are printed back |
| `language/` | Surface features: records, function types, universes, `let` and blocks, named arguments, sections, effects, sequencing, loops (`loop-combinator-design.md`), numerals, `When`, `spec fn` (`spec-functions-design.md`) |
| `language/classes/` | Traits and instances, operator designations, dispatch, `Decide` |
| `language/matching/` | The dependent match compiler, nested patterns, equation binding, `if let` |
| `language/recursion/` | `decreases`, course-of-values, mutual recursion, recursion at the top |
| `metaprogramming/` | **Start with `tactics-in-heather-design.md`**: six ways to write tactics and generators in Heather, compared on the same problems. The rest is about the previous toolchain: reflection, meta defs, generators, the host elaboration interface, registered values |
| `tactics/` | `rewrite`, `simp`, `grind`, `omega`, `linarith`, `ring`, `calc`, `norm_num`, `mono`, `induct`, `bv_decide`, `ground` |
| `native/` | The compiler: program logic, FunctionIR, one compiler, procedures, exports, layout, `runtime fn` setups, datarepr, support library discovery (`support-library-discovery.md`), the emitted code's benchmarks |
| `itrees/` | Interaction trees and coinductive itrees |
| `library/` | Library design: algebra, the separation algebra (`separation-algebra-design.md`), orders, division, reals (`creal.md`), float, strings, the parser, lib layout and style |
| `showcase/` | Example programs in the old language, which nothing checks now, and the prose around them: subtypes, setoids, relational contexts, the calculator |
| `infrastructure/` | How Heather is tested, who works where, why checking the library costs what it does (`structural-costs.md`), projects and packaging, and a reference for Codex Cloud. The rest is about the previous toolchain: caches and module images, building modules in order, `--only`, instrumentation, the web page (`web-build-design.md`), the design of its command line (`cli-design.md`) |
| `surveys/` | Paper and outside-system surveys, and whole-library assessments |
| `delam/` | The type theory before K1 (`delam/README.md` says which chapters matter) |
| `papers/` | The papers the docs and issues read, with an index |
| `archive/` | Docs whose code is gone but whose sections live code still cites |

## Where a doc goes, and when it leaves

A new design doc is named for its subject (`<subject>-design.md`) and goes in
its area's folder. When the code a doc describes is deleted or replaced, the
doc goes in the same change: deleted if nothing live cites it (mentions become
`docs/<name>.md@<rev>`, readable with `git show <rev>:docs/<name>.md`), moved
to `archive/` if code still cites its sections. A later round of the same
subject extends its doc instead of starting a new one.
