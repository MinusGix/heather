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

`parse_decimal` does the same in the first cache, where the processor learns the digits of all 600 numbers by heart. Two versions of its code, before and after a change of the compiler, in cycles for a number:

| | +0 | +8 | +16 | +24 | +32 | +40 | +48 | +56 | mean |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 170.6 instructions | 31.7 | 30.9 | 49.4 | 41.8 | 48.0 | 42.1 | 32.4 | 32.7 | 38.6 |
| 159.8 instructions | 38.6 | 31.1 | 41.7 | 33.5 | 48.2 | 42.5 | 43.9 | 31.4 | 38.9 |

At +0, where `scripts/race` looks, the change seems to cost 22%. It costs nothing. With 20,000 numbers and more, the rows are within 15% of each other.

Why isn't known. The jumps of `merge` can't be predicted, so where they and their targets lie in the processor's tables could matter, and that would not be repaired by starting loops at a
multiple of 16 or 32. So measure first, with counters for wrong guesses if the machine has them.

It also means that a difference of 10% for one program in `scripts/race` can be chance. The number of instructions isn't.

`scripts/race` takes the time at four addresses now, for gcc's and Rust's code too, and the middle one counts. gcc's code varies nearly as much. The `interpreter` of the race, over eight addresses: 9.5 to 13.0 cycles for an instruction,
and with [its tests as a tree](optimizer-tests-on-one-word-as-a-tree.md) 7.3 to 8.9. Without this I would have reported that a second routine costs `json_scan` 15%. It costs nothing.

**Done when** we know what makes `+16` slow, and the compiler avoids it.
