---
title: A function that calls itself last should jump to its start
status: closed
labels: [native,perf,optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn place(all, down, left, right, free, rows: u32, sum: u64) → u64 decreases rows.toNat() * 2 ^ 32 + free.toNat() {
    …
    place(all, down, left, right, free & (free - 1), rows, here)
}
```

The compiler makes a call of the last line. Then it has to save what it doesn't need any more, and each round of what could be a loop takes another piece of the stack.

I tried it with the seven arguments above for [queens](../bench/programs/queens/queens.hthr), and replaced the last `call` by a jump in the machine code. Cycles for a queen that is set, the
middle of eight places for the code:

| | 8 rows | 10 rows | 12 rows |
| --- | --: | --: | --: |
| as in the race, `here + place(…)` | 12.8 | 26.7 | 29.5 |
| with `sum` as an argument | 12.4 | 26.3 | 29.7 |
| and a jump, by hand | 9.3 | 22.9 | 25.5 |
| `gcc -O2` | 7.5 | 20.9 | 24.0 |

## What was done

Both steps ([design](../docs/native/compiler-design.md#a-call-of-itself-at-the-end)). A last call is the next round of a loop, and `here + place(…)` carries a sum, for each operation on words that may be regrouped.
`queens` is as it was in the source and has one `call`: 9.3 cycles for 8 rows, 22.8 for 10 and 25.1 for 12. The other half is [[loop-around-a-call-of-the-function-itself]].
