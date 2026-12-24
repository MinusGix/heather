---
title: A function that calls itself last should jump to its start
status: open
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

## What should happen

- A call of the function itself with nothing to do after it is a jump to the start, with the new arguments in place of the old ones. The theorem is the one for a loop: `place` is what its
  body says, once for each round.
- `here + place(…)` can become the form with `sum`, since `+` on words may be regrouped. gcc does this. It's a second step.
- The other half would come from the source: a loop around the first call is refused today, see [[loop-around-a-call-of-the-function-itself]].

## Done when

`place` with `sum` has one `call`.
