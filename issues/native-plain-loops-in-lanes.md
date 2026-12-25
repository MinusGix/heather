---
title: Plain loops that don't get lanes yet
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

With `import native::vectors;` a plain loop does several places in a round ([the design](../docs/native/compiler-design.md#7-reading-a-function), at "A plain loop can get the vector registers"). These loops stay as they are, and could do better.

**1. Totals that are wider than what they add,** such as `total + x.resize(64)`. The instances are found. The compiler has no `resize` on lanes, so the reader takes the step back and the report says so. The count comes from the total, and four lanes of 64 bits need four words of 32 or four bytes. Sixteen registers for a `u8` in 32 lanes would be too many: whoever adds the operation should look at that, too.

**2. `*` on words of 32 bits** in `total + k * x`. SSE2 has it for 16 bits only. It can be made of two multiplications of every other word, and three shuffles.

**3. A buffer that is longer than the count.** `for i in m { out[i] := …; }` is found for `Buffer(A, m)`, and not for `Buffer(A, k)` with `m <= k`.

**4. Neighbours that are added up first,** `Loop::each_in_groups`. It has the same loop on its left as a plain total, so something has to choose between the two.

## Done when

`total + x.resize(64)` has two loops in its code, with a theorem in [plain_loops.hthr](../lib/native/examples/plain_loops.hthr). In the [race](../bench/README.md), `sum`, `dot` and `count_bits` are written as plain loops and are no slower than those with `Lanes::` in the source.

## Log

- 2026-12-24: loops that count with a word have an equation of their own, `Native::word_in_lanes`. `for i in m { t := t + (xs[i] ⊕ ys[i]); }` with `m: u64` is `differences` in the examples. What they needed is in the library: `Lanes::Place` says that round `i` is about place `i`, however it is written, and `Loop::word_is_count` turns such a loop into one over numbers.
- 2026-12-24: a total can have several terms in a round, in any order: `c[i] + (total + a[i] * b[i])`. That is the class `Lanes::Adds`.
