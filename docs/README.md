# Docs

Design docs, guides and surveys, one folder per area of `roadmap.md`. A doc
sits where the code it describes lives, not where its round was filed.

## Read first

CLAUDE.md says when each one applies.

- `../PRINCIPLES.md`: Heather's core architectural commitments (one language to machine bytes, proof-carrying optimization, minimal kernel, honest binary auditing, independent trust roots).
- [The trust base](trust-base.md): what you trust when Heather says "proved", in plain language. Update it whenever the kernels, their shortcuts or the build path change.
- `how-heather-earns-trust.md`: the same account for the archived toolchain.
- [Core queue](../work/README.md) for current requests, handoffs and decisions.
- `roadmap.md`: the areas, their priority, the milestones.
- [The kernel's rules](kernel/k1-spec.md) and [what is proved about them](kernel/k1-metatheory.md). `kernel/type-theory-ledger.md` and `delam/` describe the kernel before K1.
- [Kernel reduction model](kernel/kernel-model-design.md) explains the probe, run-fold and partial-evaluator proofs with an example and links to their tests.
- [K0 metatheory in Heather](kernel/k0-metatheory.md) maps the remaining soundness assumptions to Lean proofs and gives the focused replay procedure.
- `kernel/trust-and-bootstrap-status.md`: end-to-end inventory of Heather's trust & bootstrap stack (`K0`, Lean 4 metatheory, `C0`/`c0_high`, `K0.5` ELF, `Ψ`/`bytes_level`), honest TCB gap audit, and staged roadmap to full verified bootstrap.
- [The fast kernel](kernel/k1-fast-kernel-design.md): design for lazy evaluation, real numbers and packed words in `k1-arena`, with the same rules as `k1`. All of it is built.
- [Review of the two K1 kernels](kernel/k1-review-2026-12.md), December 2026: what was found, which rules and checks have a test, what is left to look at, and how to run the checks again.
- [The native compiler](native/compiler-design.md) is the main reference for compilation to x86-64: the design in short, a section for each piece, the order of work and the open questions.
- [Leaving out proofs that are in scope](language/proofs-from-scope-design.md): `K.half_pos` instead of `K.half_pos(hx)`, and `h: P := by omega` for a proof that a tactic finds at each call.
- [Numerals, powers, sums and `|x|` for any class](language/class-notation-design.md): `2 * x`, `x ^ n`, `∑ i < n, f(i)` and `|x| <= e`.
- [Working on goals](language/working-on-goals-design.md): `rw`, goals by name, `apply`, and one tactic for several goals.
- [Division](language/division-design.md): `x⁻¹`, `x / y`, and the tactic `positivity` that finds the proof they need.
- [Method calls, operators on functions, and bundles](language/calls-and-bundles-design.md): `hf.add(hg)`, `f * g`, and structs for arguments that travel together.
- [Programs and the outside world](language/outside-world-design.md) says how programs read, write, wait and run forever: they are lent things with `&mut`, without effects or an `Io` value.
- [Ownership for the new compiler](language/ownership-k1-design.md): what a reference is, which ones may still be used, what one writes, the proof, and what we take from the old checker.
- [Memory](native/memory-design.md): who gives it, what happens when there is none left, what new memory holds, who gives it back, and why that needs no effects.
- [Adopting Rattle's x86 model](native/rattle-x86-model-design.md) says why the compiler is proved against that machine model, and the order of work.
- [The x86 model in `lib/x86`](native/rattle-x86-port.md) lists what is translated, every difference from upstream, and how it is compared with Rattle's Lean model.
- [The race against C and Rust](../bench/README.md): how fast the compiled code is, why, and [what would help most](../bench/what-would-help.md).
- [Native priority graph](native/priorities.md) groups parallel work, proof boundaries and integration tests.
- `native/architecture.md`: the native compiler before the K1 cutover, on one page (`owned fn`, `bytes_level`, `crates/linked`, `lift-obj`).
- `tactics/architecture.md`: map of Heather's tactic implementation (`lib/std/tactic/` vs `crates/elab/src/`, `Tac`, registries, compiled-solver direction).
- `inductives/README.md`, `language/classes/README.md`, `language/matching-and-recursion.md`, `language/modules.md`: cohesive living guides for datatypes, traits/dispatch, pattern matching/termination, and the module system.
- `compilation-vision.md`: the settled principles of native compilation.
- [Proving that the compiler will work](native/proving-the-compiler-design.md) proposes success guarantees for supported inputs and a first experiment in branch layout.
- `proof-guide.md`: how to write proofs today, with the tactics (read before writing proofs).
- `proof-patterns.md`: kernel/elaborator cost heuristics and temporary workarounds.
- `proof-ergonomics-priorities.md`: curated priority tracker for high-leverage language, tactic, and proof-perf issues.
- `library/surface-plan.md`: the notation, tactics and names being brought back or improved, and where each stands.
- `library/program-and-proof-style.md`: how definitions, data and proofs about programs should read.
- `testing-generated-terms.md`: the axes a test of generated terms varies.
- `test-value-audit.md`: when a claim is a Rust test and when a theorem.
- [Working side by side](infrastructure/parallel-work.md): which thread works where now, and in what order branches are merged.
- `agent-policy.md`: how agents work here: what to do alone, what to ask, and what to review.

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
| `metaprogramming/` | Reflection, meta defs, generators, the host elaboration interface, registered values |
| `tactics/` | `rewrite`, `simp`, `grind`, `omega`, `linarith`, `ring`, `calc`, `norm_num`, `mono`, `induct`, `bv_decide`, `ground` |
| `native/` | The compiler: program logic, FunctionIR, one compiler, procedures, exports, layout, `runtime fn` setups, datarepr, support library discovery (`support-library-discovery.md`), the emitted code's benchmarks |
| `itrees/` | Interaction trees and coinductive itrees |
| `library/` | Library design: algebra, the separation algebra (`separation-algebra-design.md`), orders, division, reals (`creal.md`), float, strings, the parser, lib layout and style |
| `showcase/` | Checked example programs (`showcases.tsv` lists them) and the prose around them: subtypes, setoids, relational contexts, the calculator |
| `infrastructure/` | Testing architecture, caches and module images, module DAG builds, `--only`, instrumentation, benchmarking, the WebAssembly build and web editor (`web-build-design.md`), the command-line frontend proposal (`cli-design.md`), standalone projects and packaging (`projects-and-packaging-design.md`) |
| `surveys/` | Paper and outside-system surveys, and whole-library assessments |
| `delam/` | The type theory (`delam/README.md` says which chapters matter) |
| `papers/` | The papers the docs and issues read, with an index |
| `archive/` | Docs whose code is gone but whose sections live code still cites |

## Where a doc goes, and when it leaves

A new design doc is named for its subject (`<subject>-design.md`) and goes in
its area's folder. When the code a doc describes is deleted or replaced, the
doc goes in the same change: deleted if nothing live cites it (mentions become
`docs/<name>.md@<rev>`, readable with `git show <rev>:docs/<name>.md`), moved
to `archive/` if code still cites its sections. A later round of the same
subject extends its doc instead of starting a new one.
