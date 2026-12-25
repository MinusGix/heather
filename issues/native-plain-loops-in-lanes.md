---
title: Plain loops that don't get lanes yet
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-25
---

With `import native::vectors;` a plain loop does several places in a round ([the design](../docs/native/compiler-design.md#7-reading-a-function), at "A plain loop can get the vector registers"). These loops stay as they are, and could do better.

**1. The largest or the smallest item,** `if most < x { most := x; }`. That is a total with `max`, which has the laws. SSE2 has it for some widths only (PMAXUB for bytes), and else it is a comparison and a choice. What is missing is the last step, where one word is made out of the lanes.

**2. A `Bool` that is found along the way,** such as `if x = 0 { any := true; }`. It is a total with `∨`, and its lanes would be answers. A loop that ends there is better, and `find` has that.

**3. Neighbours that are added up first,** `Loop::each_in_groups`. It has the same loop on its left as a plain total, so something has to choose between the two. `total + x.popcount()` would need the same: there is an instruction for one word, and none for lanes.

## Done when

The largest item of a list has two loops in its code, with a theorem in [plain_loops.hthr](../lib/native/examples/plain_loops.hthr). In the [race](../bench/README.md), `sum`, `dot` and `count_bits` are written as plain loops and are no slower than those with `Lanes::` in the source.

## Log

- 2026-12-24: loops that count with a word have an equation of their own, `Native::word_in_lanes`. `for i in m { t := t + (xs[i] ⊕ ys[i]); }` with `m: u64` is `differences` in the examples. What they needed is in the library: `Lanes::Place` says that round `i` is about place `i`, however it is written, and `Loop::word_is_count` turns such a loop into one over numbers.
- 2026-12-24: a total can have several terms in a round, in any order: `c[i] + (total + a[i] * b[i])`. That is the class `Lanes::Adds`.
- 2026-12-25: what stood here before is done. `total + x.resize(64)` for words, and for bytes with 16 in a round. Products of 32 bits. A buffer with more places than the loop has rounds, `Buffer(A, k)` with `m <= k`. And new: an `if` around a write or an addition, with `<`, `<=`, `=`, `&&`, `||` and `≠`, and with an `else` that writes to the same place. In ticks for an item, without lanes and with them, for 4,000 items: 1.97 and 0.20 for `upper`, 0.64 and 0.31 for bytes in a `u64`, 0.64 and 0.15 in a `u32`, 0.64 and 0.43 for counting a byte in a `u64`, 1.60 and 0.66 for `between`. With 15 items they are up to a third slower.
- 2026-12-25: reading such a loop took about 3 seconds, and takes less than one. The search went on after it had an instance, to see whether another one says the same, and for the reader any will do. And `m < 2^64` was opened step by step to see what number that is.
