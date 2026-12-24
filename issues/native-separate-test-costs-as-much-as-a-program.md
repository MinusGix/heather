---
title: The test that six buffers are separate takes 98.5 of the 100 million steps that a proof may take
status: open
labels: [native, perf]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

`kruskal_lists` in the race takes five lists and changes two of them. Before a call from C, a routine tests that these two have no byte in common with the others or each other. The kernel runs the compiler for this routine, and that takes 98.5 million steps. The program itself, with a heap in it and two loops, takes 34 million. (Measured by letting `text` in `crates/k1-cli/src/build/native.rs` print the fuel it used, on 35bae6941. Since da89861e5 a lookup in a `Table` is cheaper, so today it is probably less.)

The number doesn't change without the optimizer's loops, trees or guesses. So it is one long row of comparisons, and something in it grows faster than their number.

One buffer more, and such a function doesn't compile.

## Done when

The test for six buffers takes less than the program, and its cost grows in line with the number of pairs.
