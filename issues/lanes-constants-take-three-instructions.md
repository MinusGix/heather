---
title: Zero in every lane takes three instructions, and so does `!` of answers
status: open
labels: [native-codegen,performance]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

Seen in the code of the programs with lanes in the race (`bench/programs/sum_in_lanes`, `find_in_lanes`):

- Zero in every lane is `mov eax, 0; movq xmm0, rax; pshufd xmm0, xmm0, 0`. One `pxor xmm0, xmm0` does it, and `pcmpeqd xmm0, xmm0` gives all ones.
- `!` of answers makes all ones, and then an exclusive or. If the answers only go to `Lanes::any` or into a choice, nothing has to be turned over: the test can be the other way round.
- `sum_in_lanes` has zero in every lane twice, as words of 32 bits and as words of 64. The bits are the same.
- The registers are renamed at the end of the loop with four copies, on both ways out of it, before they are added up.

None of these is in a loop, so for long lists they cost nothing. They count for short ones.

## Done when

`sum_in_lanes` begins with one instruction for zero.
