---
title: Tables of constants have no machine code
status: open
labels: [k1,native,machine-code,object-files]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code, and for object files, which need a section of constants. The reader reads them, and the compiler refuses:

> cannot compile crc32: it has a table of constants

- **Tables.** Of the programs in [bench](../bench/README.md), `crc32` and `base64` need one, and SHA-256 gets its 64 constants from the caller for this reason.
  A caller who lends the table has to prove, or in C to know, that it is the right one. With the table from outside, `crc32` is already as fast as gcc's.
- **Counting bits** is done, for all processors. One loop with the instruction `popcnt` would be 2.9 to 3.6 times as fast (1.2 cycles for a word and not 4.2, [bench/what-if/popcnt](../bench/what-if/popcnt)).
  That is for a newer target, [[native-processor-levels]].

**Done when** `crc32` and `base64` in `bench` compile in their first form.
