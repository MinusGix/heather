---
title: Search for shorter instruction sequences, with proofs
status: open
labels: [native, compiler, x86, tactics, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-10
updated: 2026-12-24
---

Someone who works on the compiler wants to know: can these three instructions be two? The previous
toolchain could search for it. `heather superopt-obj` took an expression on words, tried all short
sequences, and wrote the best one as a theorem proved by `bv_decide`. `heather mine-rules-obj`
collected expressions that the optimizer couldn't improve and ran the search on them. Both are gone.

It fits the new design well. A rule in the optimizer is an ordinary theorem
(`docs/native/compiler-design.md` §9), so it doesn't matter where it comes from.

## What should happen

1. A search over short expressions in the compiler's operations (`lib/native/op.hthr`), which gives
   rules as theorems.
2. The same over instructions. There a rule names what is looked at afterwards, because most useful
   ones are false otherwise: `LEA` and `ADD` differ in the flags, a 32-bit form clears the upper half
   (Minus, 2026-12-10). A rule may also assume something about the values before.
3. A cost for each choice, from tables of the processor's timings (`profiles/llvm`).

First to find out: whether `bv_decide` takes the steps of `lib/x86/Thread` as they are.

Rules that change which memory is touched, or how long secret code takes, are not part of this.

Worth reusing: `git show legacy-final-2026-12:crates/cli/src/perf_superopt.rs` and
`perf_mine_rules.rs` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/isa-checked-peephole-rules.md`.
