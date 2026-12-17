# Heather Principles

Heather is built on a small set of architectural bets. They explain why Heather is a single language rather than a verifier bolted onto an existing compiler, and why its compiler, optimizer, and memory model live in Heather itself.

---

## 1. One language from pure mathematics to machine bytes

Most verification workflows split the world in two: a systems language for code, and a separate proof assistant for specifications and proofs, joined by an unverified extractor on one side and an unverified optimizing compiler (LLVM or GCC) on the other.

Heather puts the program, its mathematical specification, and its proof in **one dependently typed language**, and compiles directly to x86-64 machine code with a proof tying the emitted bytes back to the source definition. What you prove about a function is a theorem about the code that actually runs.

## 2. Prove the compilation; don't trust the optimizer

Optimizers are the hardest parts of compilers to get right and the easiest places for subtle miscompilations to hide. In Heather, optimization and register planning are **untrusted search** checked by a **proved replayer** (`bytes_level_replay.hthr`) and a **proved lowering** (`bytes_level_lower.hthr`).

Users can even declare new algebraic rewrite rules (`rule theorem`), and the compiler uses the rule's own proof to justify every rewrite it applies. A bad search heuristic can miss an optimization, never produce wrong machine code.

## 3. Keep the kernel minimal; put systems abstractions in libraries

Memory layout, byte-level views, ownership and borrowing (`owned fn`), dynamic arenas (`Fresh`), stack arrays (`List::on_stack`), and Linux I/O effects are **library definitions**, not baked-in kernel rules. Keeping them in the library means the trusted core stays small, and systems abstractions can evolve and compose without weakening the logical foundation.

Erased proof parameters (`∥P∥`) carry invariants at the type level and disappear completely during compilation—zero registers, zero runtime checks—so proofs clarify performance rather than tax it.

## 4. Meet existing binaries honestly

Real systems do not start from a blank slate. Rather than treating C object files as opaque axioms, Heather lifts real GCC/Clang `.o` files into its x86-64 model (`heather lift-obj`), checks the lifting by reflexivity against the instruction encoder, and proves behavioral equivalence against clean Heather specifications (`heather audit-obj`).

When Heather cannot model an opcode, relocation, or ABI convention, it refuses and reports the gap explicitly. Heather never fails open and never calls an unproved lifting "verified."

## 5. Independent verification roots, not a monolith

No single implementation should be the sole arbiter of soundness. Heather invests in an independent minimal core (`K0` in zero-dependency `#![forbid(unsafe_code)]` Rust), a Lean 4 twin (`k0_lean`, whose checking function is proved sound, and consistent for universe levels up to 3 in a `ZFSet.{4}` model, with no axioms beyond Lean's standard three), a bare-metal bootstrap (`C0` → `K0.5` zero-libc ELF64) whose proof still carries undischarged hypotheses ([`docs/kernel/trust-claims.md`](docs/kernel/trust-claims.md)), and full Lean 4 export/import interoperability so proofs can be independently checked across ecosystems.

## 6. Programs and proofs should read like craft

Verification should not require drowning a ten-line loop in a thousand lines of unreadable boilerplate. Routine obligations should close concisely (`bv_decide`, `bv_omega`, `cs_grind`, `induct_grind`, `ring`, `calc`), and every library theorem and example should be written to be read by both humans and agents.
