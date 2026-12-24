---
title: A loop that calls its own function with a changing argument is refused
status: open
labels: [elaborator,termination]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

In how many ways can queens stand on a board? One writes a loop over the free places of a row, and a call for the rows below:

```heather
import std::word;

fn place(all, down, rows: u32) → u64 decreases rows.toNat() {
    let mut count: u64 = 0;
    if some: 0 < rows {
        let mut free = all & down.complement();
        while free != 0 {
            let queen = free & (0 - free);
            count := count + place(all, down | queen, rows - 1);
            free := free & (free - 1);
        }
    } else {
        count := 1;
    }
    count
}
```

> error: this loop calls `place` with a value that changes in the loop, so the equation `place_eq` can't be proved. Write the loop as a recursive function with its own `decreases`

The message is good, and its advice works: [queens](../bench/programs/queens/queens.hthr) has the loop as a second call of `place`, with `free` as an argument and
`decreases rows.toNat() * 2 ^ 32 + free.toNat()`. But that is harder to write and to read, and it costs time: each free place is a call, and [none of them is a jump](optimizer-last-call-is-a-jump.md).

Every search that tries one thing after the other has this form: a depth-first search over the neighbours of a node, sudoku, a walk through a tree with a list of children.

## Done when

The function above is accepted, with `place_eq`.
