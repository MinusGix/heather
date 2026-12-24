---
title: Find out which optimizations actually make programs faster
reviewed: 2026-12-23
milestone: [nc-optimizer, nc-way-down]
---
## Done when
When Heather chooses how to arrange instructions or use registers, you can see how much faster the program ran, how big it got and how much longer the proof took.

## Evidence
The first measurements of the new compiler: byte loops take 1.5 to 3 times as long as `gcc -O2` without vectors, and binary search 5.6 times. Choices follow fixed rules, no processor model yet. The tables for one are in `profiles/llvm`.

## Remaining
Connect the model, first for choosing between two forms of one operation. Compare the choices on a lookup, a scanner, a sort and an allocator. Include inputs large enough to stop fitting in the CPU cache.

## Resume
Take one multiplication by a constant, which has several forms. Let the model name the cheaper one, load both as bytes from a C program and time them. `crates/k1-bench/examples/print.rs` prints the bytes.

## Handoff
See "The processor model" in §10 of the [design](../docs/native/compiler-design.md), `docs/native/performance-models-design.md` and [bench/README.md](../bench/README.md), which has `scripts/race` for the timing. The model must never be part of a proof about the result. Record the processor, input sizes, build time, checking time, peak memory and code size separately. Keep a case where the model guesses wrong if one turns up.
