# How Heather Earns Your Trust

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

Heather's full production kernel `Ψ` (`crates/kernel`, ~43k LOC of Rust) implements 4-layer DeLaM with modal code recursion, indexed inductives (`IWf`), codata (`M`), and performance accelerations. That is far smaller than an industrial compiler like LLVM, yet still too large to treat as an unexamined mathematical foundation.

To eliminate single-implementation and single-toolchain trust, Heather maintains an **independent minimal verification stack**:

| Component | What it is | How it is verified |
|---|---|---|
| **`K0` (`crates/core-kernel`)** | 3.7k LOC `#![forbid(unsafe_code)]`, zero-dependency Rust checker for Heather's layer-free Martin-Löf core (`.k0` text & `.k0b` binary certificates). | Human-auditable size + byte-for-byte parity (`diff = 0`) against `k0_lean` via `scripts/k0-crosscheck`. |
| **`k0_lean` (`crates/core-kernel/lean`)** | Independent 1.6k LOC Lean 4 checker paired with 44k LOC of machine-checked metatheory (zero `sorry`, zero Mathlib, zero custom axioms). | **Lean 4 kernel:** proves unconditional soundness (`checkEnv_sound`) against declarative typing rules and logical consistency (`Consistency.lean`, Aczel `ZFSet.{4}` model). |
| **`C0` / `c0_high` (`lib/c0/`)** | Minimal verified bootstrap compiler stack (9.1k LOC) compiling structured IR down to x86-64 machine bytes. | **Both `K0` and Lean 4 `k0_lean`** (`diff = 0`, zero axioms). |
| **`K0.5` (`--emit-k0-5`)** | Standalone 92 KB zero-libc static Linux ELF64 native checker emitted directly by Heather. | Layout, bounds, and `SYS_exit` contract proved in `K0` + Lean 4; empirically self-checked on 17 real `.k0b` certificates (15,743 decls) including its own certificate. |

### Interoperability with Lean 4 (current and planned)

Today, `heather export-k0` exports layer-free Heather modules (including core stdlib modules and the entire `C0`/`K0.5` bootstrap stack) to `.k0` certificates checked independently by both Rust `k0_check` and Lean 4 `k0_lean`.

Planned next steps expand this bridge in both directions:
- **Full Lean 4 export & import:** extending export beyond the `K0` core so proofs and verified artifacts from the full Heather stack can be exported to and checked in Lean 4—and importing Lean 4 mathematical libraries and specifications into Heather so neither ecosystem is an island.
- **Bridging `bytes_level` into `K0`/`K1`:** bringing the optimizing `owned fn` native compiler (`lib/native/bytes_level/`) and drop-in `.o` equivalence certificates into the tiny Lean-verified kernel, so third parties can re-check a drop-in binary proof with `k0_lean` or bare-metal `K0.5` without trusting Heather's 43k-LOC Rust kernel at all.

---

## 3. Grounding the machine model in physical reality

A mathematical proof can only reach as far as the formal model of the machine. If the x86-64 instruction encoder or semantics disagrees with real Intel/AMD silicon, a valid proof about the model will not match execution.

Heather treats the machine boundary explicitly:
- **Encoder & ISA grounding (`lib/std/arch/x86_64/`):** Over 120 canonical x86-64 instruction forms are differentially tested against GNU `as` (exact byte encoding) and live x86-64 CPU execution (register, flag, and memory behavior).
- **A second, independently written model (`vendor/sequent-isa/`):** [Sequent](https://github.com/SequentAI)'s HOL4 models of x86-64 ([x86-hol](https://github.com/SequentAI/x86-hol)) and A64 ([arm64-hol](https://github.com/SequentAI/arm64-hol)) are translated to Heather by script and kernel-checked. Sequent validate them against processors; the translated x86-64 model agrees with every one of their recorded hardware runs that Heather's evaluator finishes, 6,334 of 6,781: 5,139 of 5,143 scalar and SSE-integer runs, all 180 AVX-integer runs, 181 of 185 MMX runs, and 834 of 1,273 floating-point and x87 runs (the rest, chiefly binary64 and x87 extended-precision arithmetic, exhaust the evaluator and give no answer, and 48 x87 runs that depend on one processor's recorded results are not replayed). The replay writes these counts to [`vendor/sequent-isa/replay.tsv`](../vendor/sequent-isa/replay.tsv), beside the commit they are for. The translation is tested, not proved, and the A64 observations are not yet replayed ([`issues/hol-generated-isa-models.md`](../issues/hol-generated-isa-models.md)). The plan is for this model to become the single stated assumption about the processor, with Heather's own rules and encoder proved against it ([`issues/isa-model-platform-assumption.md`](../issues/isa-model-platform-assumption.md)), so that an error must be present in two independently written models to survive. Nothing in `lib/` depends on it yet.
- **Drop-in differential suites:** Compiled drop-in objects (`memchr8`, `crc32`, `sort_u64`) are assembled with GNU `as`, linked into C harnesses, and differentially tested over tens of thousands of inputs against reference implementations and libc.
- **Strictly honest binary auditing (`heather audit-obj`):** When auditing foreign `.o` files, Heather classifies every symbol into **Proved** (a declared proof checked with `--deny-axioms` over those exact bytes), **Lifted (bytes only, no contract)**, or **Gray** (relocations, unmodeled opcodes, or ABI features)—and prints the exact model and trust-boundary footer with every report. A function with no checked contract is never reported as verified.
- **Negative controls & CI-checked documentation:** Refusal tests assert that mutated implementations and false theorems fail for the expected reason (`--expectations`, inverted-compare controls on lifted GCC objects). Every code block in [`README.md`](../README.md) is verified against live repository files by [`crates/cli/tests/readme.rs`](../crates/cli/tests/readme.rs).

---

## 4. What you still have to trust today (open TCB gaps)

Trustworthiness requires naming every gap plainly rather than hiding it in footnotes. Today:

1. **Full production stack (`Ψ` vs. `K0`):** Optimizing `owned fn` / `bytes_level` proofs, `SwissTable`, `Fresh` arena ELFs, and `lift-obj` drop-in proofs are checked with zero axioms by Heather's full Rust kernel `Ψ` (43.3k LOC), **not yet** by the tiny Lean-verified `K0` checker (`export-k0` currently refuses indexed `IWf`, codata `M`, universe polymorphism, and modal DeLaM).
2. **`K0.5` functional soundness:** The standalone 92 KB `K0.5` ELF binary has machine-checked layout, fit, and `SYS_exit` proofs plus empirical self-checking, **not yet** a formal proof that exit status `0` implies declarative `K0` well-typedness (`K0Spec.EnvWF`), and it currently reads binary `.k0b` rather than human-readable `.k0` text directly.
3. **Lean `Soundness.lean` ↔ `Consistency.lean` level seam:** `Soundness.lean` proves `checkEnv` sound for arbitrary `u64` levels while `Consistency.lean` models levels `≤ 2` (in `ZFSet.{4}`); adding an explicit `--max-level 3` guard closes that seam to one theorem.
4. **Irreducible physical TCB:** The x86-64 ISA semantics vs. real silicon (today Heather's hand-written rules; §3 describes the generated model meant to replace them as the one named assumption), the Linux kernel ELF loader and syscall ABI, and the host toolchain/hardware used to build or run the checker. An emulator or binary translator standing in for the processor is a further implementation of the same manuals and is not modelled; one measured comparison (QEMU against an Intel processor) and the promises Heather declines to make because of it are in [`docs/native/system-contract-design.md`](native/system-contract-design.md) §7.

For the exact status and closure plan for each gap, see [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md).
