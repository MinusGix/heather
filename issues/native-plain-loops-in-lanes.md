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

**1. A `Bool` that is found along the way,** such as `if x = 0 { any := true; }`. It is a total with `∨`, and its lanes would be answers. A loop that ends there is better, and `find` has that.

**2. Neighbours that are added up first,** `Loop::each_in_groups`. It has the same loop on its left as a plain total, so something has to choose between the two.

**3. `total + x.popcount()`.** There is an instruction for one word, and none for lanes. Written out by hand with shifts and sums it has lanes.

**4. The last step for `max` and `min`.** No instruction puts these lanes together, so it is done one lane after the other. With 32 bytes and one round that costs more than the round saves: `smallest` takes 1.9 times as long for 40 bytes. An operation for the lower and the upper half of some lanes would do it in five steps ([halves.hthr](../lib/std/data/lanes/halves.hthr) has the proof). That is one for the machine code.

**5. A vector.** `for i in v.len() { total := total + v[i]; }` reads a block of memory place by place, and the compiler has no operation for several places of a block at once. That is with the memory first ([what isn't in it](../docs/native/push-to-memory.md), "Reading a part of a block as a buffer").

## Done when

A sum over a `Vec` has two loops in its code, or there is a reason why not. In the [race](../bench/README.md), `sum`, `dot` and `count_bits` are written as plain loops and are no slower than those with `Lanes::` in the source.

## Log

- 2026-12-24: loops that count with a word have an equation of their own, `Native::word_in_lanes`. `for i in m { t := t + (xs[i] ⊕ ys[i]); }` with `m: u64` is `differences` in the examples. What they needed is in the library: `Lanes::Place` says that round `i` is about place `i`, however it is written, and `Loop::word_is_count` turns such a loop into one over numbers.
- 2026-12-24: a total can have several terms in a round, in any order: `c[i] + (total + a[i] * b[i])`. That is the class `Lanes::Adds`.
- 2026-12-25: what stood here before is done. `total + x.resize(64)` for words, and for bytes with 16 in a round. Products of 32 bits. A buffer with more places than the loop has rounds, `Buffer(A, k)` with `m <= k`. And new: an `if` around a write or an addition, with `<`, `<=`, `=`, `&&`, `||` and `≠`, and with an `else` that writes to the same place. The largest and the smallest item. In ticks for an item, on a quiet machine:

  | | 15 items | 40 | 200 | 4,000 |
  | --- | --- | --- | --- | --- |
  | `total_bytes`, without lanes and with them | 1.13, 1.30 | 0.79, 0.65 | 0.60, 0.35 | 0.60, 0.28 |
  | the same in a `u32` | 1.17, 1.27 | 1.05, 0.53 | 0.60, 0.20 | 0.60, 0.13 |
  | `how_many` | 1.27, 1.43 | 1.21, 0.75 | 0.73, 0.47 | 0.61, 0.40 |
  | `upper` | 1.57, 1.60 | 1.85, 0.62 | 1.99, 0.26 | 1.87, 0.19 |
  | `between` | 2.27, 2.03 | 2.25, 1.06 | 1.65, 0.70 | 1.55, 0.61 |
  | `largest`, words | 1.40, 1.97 | 1.04, 0.90 | 1.09, 0.57 | 1.19, 0.50 |
  | `smallest`, bytes | 1.40, 1.40 | 1.00, **1.90** | 1.10, 0.46 | 1.23, 0.14 |
- 2026-12-25: reading such a loop took about 3 seconds of CPU time, and takes 0.6 to 0.8 now (0.1 to 0.2 without lanes). The search went on after it had an instance, to see whether another one says the same, and for the reader any will do. And `m < 2^64` was opened step by step to see what number that is.
