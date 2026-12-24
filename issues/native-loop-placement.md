---
title: The times of `parse_decimal` depend on where its code is, and nobody knows why
status: open
labels: [k1,native,machine-code,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A loop that lies across two lines of 64 bytes can take twice as long, and [the compiler avoids that now](../docs/native/compiler-design.md#where-a-routine-starts).
That explains `matmul`, `utf8_valid`, `merge` and `insertion_sort`. `merge` once took 10 cycles for a word instead of 3 at one start, and that was with older code.

`parse_decimal` isn't explained. Its loop has 79 bytes, so the rule says nothing about it. In the first cache, the processor learns the digits of all 600 numbers by heart. Two versions of its code, before and after a change of the compiler, in cycles for a number:

| | +0 | +8 | +16 | +24 | +32 | +40 | +48 | +56 | mean |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 170.6 instructions | 31.7 | 30.9 | 49.4 | 41.8 | 48.0 | 42.1 | 32.4 | 32.7 | 38.6 |
| 159.8 instructions | 38.6 | 31.1 | 41.7 | 33.5 | 48.2 | 42.5 | 43.9 | 31.4 | 38.9 |

At +0, where `scripts/race` looks, the change seems to cost 22%. It costs nothing. With 20,000 numbers and more, the rows are within 15% of each other.

My guess: the processor finds what it has learned about a jump by the addresses of the last jumps. At some starts two of them share a place, and one is forgotten. If that is so, the compiler can't choose well.
Counters for wrong guesses would show it, and the machine that I have has none.

It also means that a difference of 10% for one program in `scripts/race` can be chance. The number of instructions isn't.

`scripts/race` takes the time at four addresses now, for gcc's and Rust's code too, and the middle one counts. gcc's code varies nearly as much. The `interpreter` of the race, over eight addresses: 9.5 to 13.0 cycles for an instruction,
and with [its tests as a tree](optimizer-tests-on-one-word-as-a-tree.md) 7.3 to 8.9. Without this I would have reported that a second routine costs `json_scan` 15%. It costs nothing.

**Done when** we know what makes `+16` slow, and the compiler avoids it.
