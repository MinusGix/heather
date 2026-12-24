---
title: A small checker proved down to its machine code
status: open
labels: [kernel, metatheory, design, lost-in-cutover, ask-minus]
area: kernel
milestone: [none]
created: 2026-12-05
updated: 2026-12-24
---

A small checker that was itself proved correct in Heather and compiled to a program without libc. The previous toolchain had it, and most of its proofs are gone.

There are two parts:

- **K0**, a kernel of about 2,600 lines in Rust with a twin in Lean (`crates/core-kernel`). The Lean one is proved sound for its rules. Both are here, but nothing sends them the library any more: `heather export-k0` and the tests that swept the library are gone. `crates/k1-k0-check` compares K0 with today's kernels in 43 small tests, all written by hand. A cheap step: random terms without inductive types, which K0 doesn't have, checked by K0, `k1` and `k1-arena`. The two others are compared with each other already, but they share their authors. It translates definitions without data types, and K0 has no data types declared by name. The old command wrote them out as encodings (`git show legacy-final-2026-12:crates/cli/src/export_k0.rs`, 1,937 lines).
- **K0.5**, the same checker written in Heather and proved down to its machine code: if the program reads a certificate and exits with 0, the certificate is well typed. Its algorithm is here (`lib/c0`, 21 files), and nearly all proofs about it aren't.

## What it reached

On 9,466 declarations of its own proof, the Rust and the Lean checker accepted all. The compiled program accepted 8,912 on its own, refused none, and gave up on the rest for lack of steps.

## What is missing

`lib/c0/README.md` has the table with the first missing thing for each file. In groups:

- The little language C0 with its compiler and program logic: `c0`, `c0_asm`, `c0_call`, `c0_func`, `c0_ir`, `c0_mem`, `c0_high`, `c0_high_hoare`, `c0_high_state`.
- Correctness of each part of the checker: `k0_5_*_sound` (parser, arena, conversion, inference, environment, start of the program).
- The algorithm and its proof against the rules: `k0_alg`, `k0_red_sound`, `k0_regularity`, `k0_sort_valid`.
- The logical relation: [[definitional-inversion-domain-model]].

All at `git show legacy-final-2026-12:lib/c0/<name>.hthr`. `scripts/k0-5-verify` and `scripts/k0-crosscheck` still exist and drive missing pieces.

## What to decide first

The machine-code half stood on the old x86 model and on C0. With the new compiler, the checker would be an ordinary Heather function that `lib/native` compiles ([docs/native/compiler-design.md](../docs/native/compiler-design.md)), and only the proof about the algorithm carries over. `docs/kernel/k1-self-hosting-plan.md` aims at K1 itself in Heather. So maybe K0.5 comes back as a proof about K1's small kernel, and C0 not at all.

## Gaps that the old one had, not to repeat

- The bytes of the emitted file were written by a Rust encoder. No theorem and no test compared them with the proved program.
- With empty input, or a header that asked for validation only, it exited with 0 without checking anything. An exit of 0 must be a verdict for every input.
- The bound on universe levels was a premise of the theorem, and the program didn't check it.
- It compared terms without remembering anything and had a fixed number of steps. That is why it gave up on 554 declarations. Remembering results has to be part of the proof from the start.
- No Lean version was pinned for the Lean twin.

## Done when

A checker for our proofs, written in Heather, has a theorem "exit 0 means well typed" that ends at its bytes, and it accepts its own proof.

**A file that is still here isn't always a proof.** `lib/c0/k0_fund_main.hthr` takes a `FundModel` and `FundLaws` as premises, and
nothing in `lib` supplies them. What did is gone with the metatheory ([[definitional-inversion-domain-model]]). Also gone are the C0
language's compiler (9 files, 479 theorems) and the checker's soundness down to its bytes (21 files, 1,725 theorems).

The text before the move to K1: `git show legacy-final-2026-12:issues/core-kernel-bootstrap.md`.

## From merged issues

- [[k0-5-check-env-cold-cache-and-start-syscall]]: The theorem about the whole program went from the read system calls over the parser to the exit code, with one premise left (`hdom`, about what the parser returns).
- [[k0-5-whnf-conv-cache-and-fuel]]: An experiment with a table of results and with several substitutions at once checked 3,784 of 4,065 declarations, against 24 that ran out of steps and 257 that depended on them. Its proof broke first at the invariants of the table and of the stack. `lib/c0/k0_batch.hthr` has the theorem about several substitutions at once.
- [[c0-high-hoare-vcgen-tactic]]: - [[c0-high-hoare-vcgen-tactic]]: Proofs about C0 programs threaded each step, each variable and each "these areas are apart" by hand. A new program logic should compute what is left to show from the program, as `Program::run` does for machine code (`lib/x86/Thread/Program.hthr`), and give the arithmetic to `omega`.
