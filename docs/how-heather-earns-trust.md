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

Heather's production kernel `Ψ` (`crates/kernel`, about 59k lines of Rust) implements 4-layer DeLaM with modal code recursion, indexed inductives (`IWf`), codata (`M`), and performance accelerations. It has no mechanized soundness proof. It is far smaller than an industrial compiler, and still too large to treat as an unexamined foundation.

So the layer-free part of the theory has a second, much smaller checker, and that checker has a twin with a proof. What each one is, and what stands behind it:

| Component | What it is | What stands behind it |
|---|---|---|
| **`K0` (`crates/core-kernel`)** | A Rust checker for Heather's layer-free Martin-Löf core, about 5.5k lines, no dependencies, `#![forbid(unsafe_code)]`. Reads `.k0` text certificates. | Not verified. Small enough to read, and held to its Lean twin: `scripts/k0-crosscheck` compares the two on real certificates, and `scripts/k0-conformance` on a corpus of malformed and ill-typed ones plus several thousand one-token mutations. |
| **`k0_lean` (`crates/core-kernel/lean`)** | The same checker written in Lean 4, with its metatheory (about 73k lines of proof, no Mathlib, no `sorry`). | The Lean 4 kernel checks `checkEnvFast_sound`: what the checking function accepts is well typed by the declarative rules. With `--max-level 3` and no axioms admitted, `checkEnvFast_le3_consistent`: it accepts no proof of `Empty`. Both use Lean's three standard axioms and no others; the build fails if that changes. The file reader, the command line and the thread pool behind `--parallel` are not covered by those theorems. |
| **`C0` / `c0_high` (`lib/c0/`)** | A small compiler from a structured IR to x86-64 bytes, used to build K0.5. | Its soundness theorems are exported to `.k0` and accepted by both `k0_check` and `k0_lean`. |
| **`K0.5` (`heather export k0 --emit-k0-5`)** | The K0 checker as a 198,628-byte static Linux executable with no libc, written in `C0` and assembled by Heather. | A theorem about its machine code, under stated hypotheses, checked by `Ψ` and exported to both K0 checkers. The hypotheses still include laws about memory and Linux that no model has been shown to satisfy, and one that current certificates do not meet; see §4. |

The claims, each with its theorem, hypotheses, checker and command, are in [`docs/kernel/trust-claims.md`](kernel/trust-claims.md). The audit that produced the corrections is [`docs/kernel/trust-audit-2026-12.md`](kernel/trust-audit-2026-12.md).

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
- **A second, independently written model (`vendor/sequent-isa/`):** [Sequent](https://github.com/SequentAI)'s HOL4 models of x86-64 ([x86-hol](https://github.com/SequentAI/x86-hol)) and A64 ([arm64-hol](https://github.com/SequentAI/arm64-hol)) are translated to Heather by script and kernel-checked. Sequent validate them against processors; the translated x86-64 model agrees with every one of their recorded hardware runs that Heather's evaluator finishes: 5,139 of 5,143 scalar and SSE-integer runs, all 180 AVX-integer runs, and 583 of 957 floating-point runs (the rest, chiefly binary64 arithmetic, exhaust the evaluator and give no answer). The translation is tested, not proved, and the A64 observations are not yet replayed ([`issues/hol-generated-isa-models.md`](../issues/hol-generated-isa-models.md)). The plan is for this model to become the single stated assumption about the processor, with Heather's own rules and encoder proved against it ([`issues/isa-model-platform-assumption.md`](../issues/isa-model-platform-assumption.md)), so that an error must be present in two independently written models to survive. Nothing in `lib/` depends on it yet.
- **Drop-in differential suites:** Compiled drop-in objects (`memchr8`, `crc32`, `sort_u64`) are assembled with GNU `as`, linked into C harnesses, and differentially tested over tens of thousands of inputs against reference implementations and libc.
- **Strictly honest binary auditing (`heather audit-obj`):** When auditing foreign `.o` files, Heather classifies every symbol into **Proved** (a declared proof checked with `--deny-axioms` over those exact bytes), **Lifted (bytes only, no contract)**, or **Gray** (relocations, unmodeled opcodes, or ABI features)—and prints the exact model and trust-boundary footer with every report. A function with no checked contract is never reported as verified.
- **Negative controls & CI-checked documentation:** Refusal tests assert that mutated implementations and false theorems fail for the expected reason (`--expectations`, inverted-compare controls on lifted GCC objects). Every code block in [`README.md`](../README.md) is verified against live repository files by [`crates/cli/tests/readme.rs`](../crates/cli/tests/readme.rs).

---

## 4. What you still have to trust today (open TCB gaps)

Trustworthiness requires naming every gap plainly rather than hiding it in footnotes. Today:

1. **Production stack (`Ψ` vs. `K0`):** Everything Heather proves is checked by `Ψ`. The part that is also exported to `K0` and its Lean twin is the layer-free fragment: `heather export k0` refuses indexed `IWf`, codata `M`, universe polymorphism and modal DeLaM, so programs that use those rest on `Ψ` alone. [`trust-claims.md`](kernel/trust-claims.md) lists which roots have been exported and checked.
2. **`K0.5` is not yet a trust root.** Its theorem `k0_5_start_strict_sound` says that when the program runs on input beginning `k0 1` and exits 0, the input parses to an environment that is well typed. It assumes laws about memory, the stack and Linux that have not been shown to hold of any model, and a bound on the parsed certificate that no certificate with a declaration satisfies as currently stated. The executable also exits 0 on empty input and on its binary input format's unchecked modes. Each of these has an issue: [`k0-5-start-theorem-vacuous-hdom`](../issues/k0-5-start-theorem-vacuous-hdom.md), [`k0-5-law-records-uninstantiated`](../issues/k0-5-law-records-uninstantiated.md), [`k0-5-input-validation`](../issues/k0-5-input-validation.md).
3. **What the Lean theorem does not reach:** the bytes-to-declarations decoder, `Main`, and the worker pool behind `k0_lean --parallel` are ordinary unproved Lean ([`k0-lean-driver-and-decoders-unproved`](../issues/k0-lean-driver-and-decoders-unproved.md)). Consistency is proved for universe levels up to 3 and needs `--max-level 3` on the command line. The exporter from `Ψ` to `K0` is untrusted for soundness, but a human still has to read the exported statement to know it says what the Heather source says.
4. **Irreducible physical TCB:** The x86-64 ISA semantics vs. real silicon (today Heather's hand-written rules; §3 describes the generated model meant to replace them as the one named assumption), the Linux kernel ELF loader and syscall ABI, and the host toolchain/hardware used to build or run the checker. An emulator or binary translator standing in for the processor is a further implementation of the same manuals and is not modelled; one measured comparison (QEMU against an Intel processor) and the promises Heather declines to make because of it are in [`docs/native/system-contract-design.md`](native/system-contract-design.md) §7.

For the exact status and closure plan for each gap, see [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md).
