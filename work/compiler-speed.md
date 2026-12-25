---
title: Find out which optimizations actually make programs faster
reviewed: 2026-12-24
milestone: [nc-optimizer, nc-way-down]
---
## Done when
When Heather chooses how to arrange instructions or use registers, you can see how much faster the program ran, how big it got and how much longer the proof took.

## Evidence
[The race](../bench/results/README.md) measures programs next to C and Rust. Seven are larger: an interpreter, LZ4, a scanner for JSON, a radix sort, a hash table, a search and a regular expression. [What would help](../bench/what-would-help.md) had four changes, and all are done. [The race for searching](../bench/search/README.md) is beside `rg`: as fast for a word, and 1.1 to 2.3 times as long for patterns. In the middle ours take as long as `gcc -O2`'s, and 1.1 times as long as with `gcc -O3 -march=native`. Proofs take part in it too: `heather build --report` says how many steps of the kernel each needs. [A model of the processor](../docs/native/processor-model-design.md) is built and compared with all of them. The compiler's choices still follow fixed rules.

## Remaining
Connect the model, first for [a jump or a choice](../issues/optimizer-infers-from-a-processor-model.md). Compare the choices on a lookup, a scanner, a sort and an allocator. Include inputs large enough to stop fitting in the CPU cache.

## Resume
Take `lower_bound` and `merge` of the race. Make the steps of a round for a jump and for a choice, and ask `usual_processor.wants_choice`. `scripts/race lower_bound merge` shows whether it was right.

## Handoff
See "The processor model" in §10 of the [design](../docs/native/compiler-design.md), [the design of the model](../docs/native/processor-model-design.md), [bench/README.md](../bench/README.md) for `scripts/race`, and [bench/clock](../bench/clock/README.md) for `scripts/clock`, which says why a program is slow. The model must never be part of a proof about the result. Record the processor, input sizes, build time, checking time, peak memory and code size separately. The cases where the model guesses wrong are in its design.
