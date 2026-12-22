# How Heather Earns Your Trust

> **This describes the archived toolchain** (tag `legacy-final-2026-12`): the old
> kernel, `K0.5` and the proved native compiler. For what you trust today, read
> [the trust base](trust-base.md).

A compiler that claims its output is mathematically proved makes a far stronger promise than a test suite. A test suite checks the inputs you thought of; a proof claims that *every* valid input behaves as specified—down to the machine bytes that execute. If the proof checker can be fooled, or if the compiler silently drops an assumption between source and assembly, a green build is worse than no proof at all.

Large parts of Heather—library proofs, tactics, optimizer searchers, and compiler infrastructure—are built with heavy automation and AI assistance. That makes the trust question sharp and concrete: **what do you actually have to trust when Heather says a program is proved, and why should you believe it?**

For the full engineering ledger of LOC counts, theorem names, and open gaps, see [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md).

---

## 1. Proof finding is untrusted; proof checking is small

Heather separates **finding** a proof or an optimized compilation plan from **checking** it:

- **Untrusted producers:** the elaborator (`crates/elab`), tactics (`lib/std/tactic/`), SAT/bit-vector solvers (`bv_decide`), register planners (`bytes_level_plan`), optimizer searchers (`bytes_level_search`), and foreign-object lifters (`heather lift-obj`). Any bug—or adversarial shortcut—in these components can cause a proof or compilation to fail, but cannot make the kernel accept a false theorem.
- **Proof-carrying optimization:** Heather's optimizer does not transform IR on trust. An untrusted searcher proposes a rewrite plan using rules registered as proved theorems (`rule theorem`), and a proved plan-replayer (`bytes_level_replay.hthr`) justifies every step against the kernel before assembly is written.
- **Proof-carrying lifting:** When `heather lift-obj` decodes a foreign `.o` file produced by GCC or Clang, the lifted `Prog` is not trusted as a decoder output—the generated module proves by reflexivity (`refl`) that assembling the lifted instructions reproduces the exact bytes of the object file.
- **No silent axioms or partial checks:** `heather check --deny-axioms` refuses any declaration whose transitive closure reaches a user axiom, and `heather axioms <target>` prints the exact axiom closure of any item. Opt-in caches (`--cache`) explicitly report what was replayed rather than re-checked; an unflagged `heather check` checks everything from scratch.

---

## 2. Independent verification roots (`K0`, Lean 4, and `K0.5`)

Heather's full production kernel `Ψ` (`crates/kernel`, more than 40k lines of Rust) implements 4-layer DeLaM with modal code recursion, indexed inductives (`IWf`), codata (`M`), and performance accelerations. That is far smaller than an industrial compiler like LLVM, yet still too large to treat as an unexamined mathematical foundation, and nothing proves it sound.

So that a proof does not rest on one implementation and one toolchain, Heather keeps a second, much smaller stack that rechecks exported proofs:

| Component | What it is | How it is verified |
|---|---|---|
| **`K0` (`crates/core-kernel`)** | A few thousand lines of `#![forbid(unsafe_code)]`, zero-dependency Rust: the checker `k0_check` for Heather's layer-free Martin-Löf core, reading `.k0` text certificates. | **Not proved.** It is small enough to read, and every replay script compares it with `k0_lean`: `scripts/k0-crosscheck` fails unless the two lists of verified declarations are identical (`diff = 0`). |
| **`k0_lean` (`crates/core-kernel/lean`)** | An independent Lean 4 checker for the same core, with its metatheory (no `sorry`, no Mathlib, no added axioms). It runs the arena-based `FastCheck` by default; `--legacy` selects the original tree-walking `Check.lean`. | **Lean 4's kernel.** The default and the legacy checker are each proved sound for the declarative rules of `Spec/Declarative.lean` (`checkEnvFast_sound`, `checkEnv_sound`). With `--max-level 3` and axioms disallowed, each is proved consistent in an Aczel `ZFSet.{4}` model (`checkEnvFast_le3_consistent`, `checkEnv_le3_consistent`). |
| **`C0` / `c0_high` (`lib/c0/c0*.hthr`)** | The minimal bootstrap compiler, from a structured IR down to x86-64 machine bytes. | Its soundness theorems replay in **both `K0` and `k0_lean`** (`diff = 0`, zero axioms). |
| **`K0.5` (`--emit-k0-5`)** | A standalone, zero-libc static Linux x86-64 ELF (198,628 bytes) that reads a `.k0` text certificate on stdin and checks it. Its parser, arena validation and checker are compiled by `c0_high`. | **`k0_5_start_strict_sound`** (`lib/c0/k0_5_start_sound.hthr`): in Heather's model of x86-64 and Linux, a run of the program that reads `.k0` text and exits with status `0` implies that the text parses to an environment satisfying the declarative rules (`K0StrictEnvWF`). The theorem and everything under it replay in both `K0` and `k0_lean`. What it assumes is listed in §4. |

The `K0.5` proofs are certificates like any other. [`scripts/k0-5-verify`](../scripts/k0-5-verify) exports nine root theorems (the `_start` theorem and its level-bounded variant, the parser and arena contracts, the ELF package theorems and the lemmas joining the stages) with everything they depend on, and replays the file in both checkers under `--strict --max-level 3`. The last recorded run of both checkers, on 2026-12-15, accepted 9,466 of 9,466 declarations in each, with no axioms, no skips and identical verdict lists. The library has grown since: re-exported on 2026-12-17 (commit `505db5463`), the certificate has 9,525 declarations, and `k0_check` accepts all of them. `k0_lean` has not been run on that export.

Running the emitted ELF on its own certificate is a separate test, and it does not pass yet. On the 2026-12-17 export the ELF verified 8,971 of the 9,525 declarations and rejected none. It skipped 50 declarations and the 504 that depend on them, and exited with status `21`. The status document attributes the skips to its node arena filling up.

### The four checkers in four columns

Verified-kernel projects are usually compared on four things: a formal specification of the type theory, a proof that the specification is consistent, a proof that the checker is sound for it, and a proof that the checker is complete for it. This is where Heather's four checkers stand. An empty cell means that nothing of that kind exists, and an entry in italics is weaker than what the column asks for.

| Checker | Specification | Consistency | Soundness | Completeness |
|---|---|---|---|---|
| **`Ψ`** (`crates/kernel`) | *Prose only:* [`type-theory-ledger.md`](kernel/type-theory-ledger.md), [`docs/delam/`](delam/README.md) | | | |
| **Rust `K0`** (`k0_check`) | *None of its own; written to follow `Declarative.lean`* | | *No proof; its verdicts are compared with `k0_lean`'s on each certificate* | |
| **Lean `k0_lean`** | `Spec/Declarative.lean` (`HasType`, `DefEq`) | `checkEnv_le3_consistent`, `checkEnvFast_le3_consistent`: universe levels within 3, no axioms | `checkEnv_sound`, `checkEnvFast_sound`: every accepted declaration has a declarative derivation, at any level | |
| **`K0.5`** ELF | [`lib/c0/k0_spec.hthr`](../lib/c0/k0_spec.hthr), a transcription of `Declarative.lean` into Heather | | `k0_5_start_strict_sound`: exit `0` on `.k0` text implies `K0StrictEnvWF`, under the premises in §4 | |

How to read it:

- **Specification.** There is one formal specification, of the small `K0` core, and it is written twice: once in Lean and once in Heather. Nothing proves the two copies equal. The theory `Ψ` implements is far larger and has only prose. `lib/kernel_model/` proves properties of a small model of the evaluator's shortcuts, not of the Rust code.
- **Consistency.** The one consistency proof is on the Lean side. It covers environments checked with `--max-level 3` and axioms disallowed, and it is relative to Lean's own logic, since the model is built inside Lean. Above level 3 there is no consistency statement. `K0.5` has none of its own: `k0_5_start_strict_sound_le3` concludes the level-bounded form of well-formedness, but takes the level bound as a premise, because the ELF does not check it.
- **Soundness.** Two checkers are proved sound: the Lean checker, by Lean's kernel, and the `K0.5` machine code, by a Heather proof that `K0` and `k0_lean` both replay. `Ψ` and the Rust `K0` are not.
- **Completeness.** No checker has a completeness theorem. All four run on bounded fuel and may give up on a well-typed declaration. The replay scripts run in strict mode, where a skipped declaration fails the run.

### Interoperability with Lean 4 (current and planned)

Lean plays two different parts here.

**As the host of `k0_lean`.** `heather export k0` writes layer-free Heather declarations to `.k0` certificates, which Rust `k0_check` and Lean `k0_lean` check independently. Lean's kernel checks the proofs *about* `k0_lean`; the Heather theorems themselves are data that `k0_lean` reads. Beyond core stdlib modules and the `C0`/`K0.5` stack, the corpus replayed this way now includes the optimizing native compiler: the `bytes_level` backend ([`scripts/k0-bytes-level-verify`](../scripts/k0-bytes-level-verify)), the generic `owned fn` compiler theorems ([`scripts/k0-owned-optimized-verify`](../scripts/k0-owned-optimized-verify)) and six concrete compiled programs ([`scripts/k0-owned-concrete-verify`](../scripts/k0-owned-concrete-verify)).

**As a target for Heather's own declarations.** A prototype (`crates/export`, run by `scripts/export-recheck`) translates kernel declarations and hands them to Lean's kernel directly, so that a Heather theorem becomes a Lean theorem. Its last recorded sweep is dated 2026-10-23 ([`export-fragment-design.md`](library/export-fragment-design.md) §7): of 3,921 bindings in 54 `lib/std` modules, 3,833 were exported and 88 refused (86 for codata `M`, 2 for mentioning a refused one), and Lean's kernel accepted all of the exported ones but 17. It is an opt-in script outside the test suite. The translation of statements and each target's hand-written prelude are trusted.

Still planned:

- **Exporting the rest.** `lift-obj` drop-in equivalence certificates, 64-bit `bv_omega` specification proofs and codata are not yet exported to `.k0`, so a third party cannot yet re-check a drop-in binary proof without `Ψ`.
- **Importing from Lean.** Translating Lean statements and proofs into Heather is at the design stage ([`issues/lean-translation-fragment.md`](../issues/lean-translation-fragment.md)).

---

## 3. Grounding the machine model in physical reality

A mathematical proof can only reach as far as the formal model of the machine. If the x86-64 instruction encoder or semantics disagrees with real Intel/AMD silicon, a valid proof about the model will not match execution.

Heather treats the machine boundary explicitly:
- **Encoder & ISA grounding (`lib/std/arch/x86_64/`):** Over 120 canonical x86-64 instruction forms are differentially tested against GNU `as` (exact byte encoding) and live x86-64 CPU execution (register, flag, and memory behavior).
- **A second, independently written model (`vendor/sequent-isa/`):** [Sequent](https://github.com/SequentAI)'s HOL4 models of x86-64 ([x86-hol](https://github.com/SequentAI/x86-hol)) and A64 ([arm64-hol](https://github.com/SequentAI/arm64-hol)) are translated to Heather by script and kernel-checked. Sequent validate them against processors; the translated x86-64 model agrees with every one of their recorded hardware runs that Heather's evaluator finishes: 5,139 of 5,143 scalar and SSE-integer runs, all 180 AVX-integer runs, and 583 of 957 floating-point runs (the rest, chiefly binary64 arithmetic, exhaust the evaluator and give no answer). The translation is tested, not proved, and the A64 observations are not yet replayed ([`issues/hol-generated-isa-models.md`](../issues/hol-generated-isa-models.md)). The plan is for this model to become the single stated assumption about the processor, with Heather's own rules and encoder proved against it ([`issues/isa-model-platform-assumption.md`](../issues/isa-model-platform-assumption.md)), so that an error must be present in two independently written models to survive. Nothing in `lib/` depends on it yet.
- **The model that the compiler will be proved against (`lib/x86/`):** Rattle's x86-64 model, translated by script. Heather's kernel computes what it does and compares that with real processors: all 6,280 observations that Sequent recorded on a Zen 4 agree, and so do 5,977 of 6,006 random instructions on an Intel server processor. The other 29 were too much work to prove, and no difference was found. [Results, and what was not tested](native/rattle-x86-port.md#checking-it-against-real-processors).
- **Drop-in differential suites:** Compiled drop-in objects (`memchr8`, `crc32`, `sort_u64`) are assembled with GNU `as`, linked into C harnesses, and differentially tested over tens of thousands of inputs against reference implementations and libc.
- **Strictly honest binary auditing (`heather audit-obj`):** When auditing foreign `.o` files, Heather classifies every symbol into **Proved** (a declared proof checked with `--deny-axioms` over those exact bytes), **Lifted (bytes only, no contract)**, or **Gray** (relocations, unmodeled opcodes, or ABI features)—and prints the exact model and trust-boundary footer with every report. A function with no checked contract is never reported as verified.
- **Negative controls & CI-checked documentation:** Refusal tests assert that mutated implementations and false theorems fail for the expected reason (`--expectations`, inverted-compare controls on lifted GCC objects). Every code block in [`README.md`](../README.md) is verified against live repository files by [`crates/cli/tests/readme.rs`](../crates/cli/tests/readme.rs).

---

## 4. What you still have to trust today (open TCB gaps)

Trustworthiness requires naming every gap plainly rather than hiding it in footnotes. The gap labels (A4, B2, …) are the status document's. Today:

1. **Most of Heather is still checked by `Ψ` alone (Gap A4, partly closed).** `Ψ` has no soundness proof and no formal specification (§2). What no longer rests on it alone is what the replay scripts export to `K0` and `k0_lean`: the `C0`/`K0.5` stack, the `bytes_level` backend, the generic `owned fn` compiler theorems (`owned_end_to_end_replayed`, `owned_end_to_end_arena`), and six concrete compiled programs (`memchr8`, `ident_end`, `echo_fresh`, `sort_u64`, `key_tag`, `crc32`). Everything else has `Ψ` as its only checker: `lift-obj` drop-in equivalence proofs, the `SparseSet` and `SwissTable` proofs, 64-bit `bv_omega` specification proofs, and anything that uses indexed `IWf`, codata `M`, universe polymorphism or modal DeLaM, all of which `heather export k0` refuses.
2. **`K0.5`: what the soundness theorem assumes (Gaps A1 and A2 closed; A5, C1 and C2 open).** The formal proof this section used to list as missing now exists: `k0_5_start_strict_sound` takes a run of the `_start` program that reads `.k0` text and exits `0`, and concludes that the text parses to a declaratively well-typed environment. The verified parser (`lib/c0/k0_5_parse*.hthr`) is part of that program, so a certificate reaches the checker without passing through a Rust `.k0b` encoder. The theorem carries no metatheory hypotheses, but it is not free of premises, and some of what stands between it and the file you run is not proved:
   - **The machine and the operating system (Gaps C1, C2).** It is a theorem about Heather's x86-64 instruction model and Linux syscall-trace model. It assumes the program's bytes are loaded at their address, a 2 GiB region at `0x500000` that is readable, writable and disjoint from code and stack, about 385 KiB of stack, memory that obeys the model's byte-store laws, and syscalls that answer as the model says until stdin reaches end of file.
   - **Input-domain bounds.** It assumes stdin is under 128 MiB, and that the parsed certificate has at most 20 million nodes, declarations that point inside the node table, and variable indices below 2⁵⁰ (the hypothesis `hdom`). These are premises. Nothing yet proves that the program rejects input outside them.
   - **The bytes on disk.** The theorem is about the Heather term `k0_5_elf_prog()`. `--emit-k0-5` writes the file with a separate Rust encoder (`assemble_prog_numbers` in `crates/cli/src/export_k0.rs`) and compares only the code length with the proved program. No proof and no test shows that the emitted bytes are the proved ones.
   - **Text input only.** The theorem covers input that begins with `k0 1`. The same binary still accepts the older `.k0b` layout, including a validate-only mode that exits `0` without type checking, and empty input also exits `0`. Status `0` is a verdict only when the input is the `.k0` text you meant to check.
   - **Its specification and the level bound.** The conclusion is stated against `lib/c0/k0_spec.hthr`, which is not proved equal to the Lean rules it transcribes. The ELF does not enforce `--max-level 3`; the level-bounded theorem takes the bound as a premise. So the consistency proof of item 3 covers what `k0_lean` accepts, not what `K0.5` accepts.
   - **Capacity (Gap A5).** The ELF does not yet get through its own certificate (§2). It reports skipped declarations and exits with status `21`, which is a refusal to vouch and not an acceptance. Until that run passes, `K0.5` checking its own proof remains a goal.
3. **Lean side: the level seam is closed; the parser and statement readback are not (Gap A3 closed; B2, C3 open).** `--max-level 3` exists in both `k0_check` and `k0_lean`, every replay script passes it, and `checkEnv_le3_consistent` gives every environment accepted under it, with axioms disallowed, a set-theoretic model, so that no accepted declaration has type `Empty` (`checkEnv_le3_no_empty`). What remains:
   - **The certificate parser.** The Lean theorems start from decoded declarations. `Wire.lean`, which turns the bytes of a `.k0` file into those declarations, is unverified.
   - **Statement readback.** A checker certifies the statement that is in the certificate. Whether that statement says what you think it says (no vacuous premise, no hidden `False → …`) is for a person to judge, from the `.k0` text or from `k0_check --print-roots`, whose printer is also unverified.
   - **Lean itself (Gap C3).** Lean's kernel checks the metatheory, and the recorded axiom audit lists only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The `k0_lean` binary is that checker as compiled by Lean's compiler and a C toolchain. The repository does not pin a Lean version.
4. **Rust `k0_check` is not proved equal to `k0_lean` (Gap B3).** Their agreement is tested on every certificate replayed, declaration by declaration, and has never been proved. For a verdict that rests on a proved checker, run `k0_lean`. `k0_check` is then a fast second opinion.
5. **Irreducible physical TCB (Gaps C1–C3):** The x86-64 ISA semantics vs. real silicon (today Heather's hand-written rules; §3 describes the generated model meant to replace them as the one named assumption), the Linux kernel ELF loader and syscall ABI, and the host toolchain/hardware used to build or run the checker. An emulator or binary translator standing in for the processor is a further implementation of the same manuals and is not modelled; one measured comparison (QEMU against an Intel processor) and the promises Heather declines to make because of it are in [`docs/native/system-contract-design.md`](native/system-contract-design.md) §7.

For the exact status and closure plan for each gap, see [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md).
