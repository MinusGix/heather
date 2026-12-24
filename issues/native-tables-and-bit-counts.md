---
title: Tables of constants and counting bits have no machine code
status: open
labels: [k1,native,machine-code,object-files]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code, and for object files, which need a section of constants. The reader reads both, and the compiler refuses them:

> cannot compile crc32: it has a table of constants
> cannot compile count_bits: it counts bits

- **Tables.** Of the programs in [bench](../bench/README.md), `crc32` and `base64` need one, and SHA-256 gets its 64 constants from the caller for this reason.
  A caller who lends the table has to prove, or in C to know, that it is the right one. With the table from outside, `crc32` is already as fast as gcc's.
- **Counting bits.** `x.popcount()` is one instruction, `popcnt`. Written with masks and a multiplication it is 2.9 to 3.6 times as slow
  (4.2 cycles for a word, against 1.2, [bench/what-if/popcnt](../bench/what-if/popcnt)). Section 10 of the [design](../docs/native/compiler-design.md) says for which processors it can be used.

**Done when** `crc32`, `base64` and `count_bits` in `bench` compile in their first form.
