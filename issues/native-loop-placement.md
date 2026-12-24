---
title: The same loop takes up to three times as long at another address
status: open
labels: [k1,native,machine-code,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. Nobody chooses where a loop starts, and it can matter more than everything in the loop. This is `merge` of
[bench](../bench/README.md) with 4,096 words, with 0 to 48 bytes of `nop` before the function. The bytes of the function are the same in each row:

| | +0 | +16 | +32 | +48 | instructions for a word |
| --- | --: | --: | --: | --: | --: |
| with saves in the loop | 3.67 | **10.23** | 3.22 | 2.87 | 20.7 |
| saved before the loop | 4.02 | 3.94 | 3.42 | 4.50 | 18.7 |

The numbers are cycles for a word, on an Intel Xeon (family 6, model 207), in one run of three rounds. With 131,072 words and more the rows are within 11% of each other. gcc's code takes 3.02.

Why isn't known. The jumps of `merge` can't be predicted, so where they and their targets lie in the processor's tables could matter, and that would not be repaired by starting loops at a
multiple of 16 or 32. So measure first, with counters for wrong guesses if the machine has them.

It also means that a difference of 10% for one program in `scripts/race` can be chance. The number of instructions isn't.

**Done when** we know what makes `+16` slow, and either the compiler avoids it, or `scripts/race` takes the time at several addresses.
