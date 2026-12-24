---
title: Reading a loop with a fixed number of rounds runs the loop: 11 s for 64 × 64
status: open
labels: [native,reader,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import native::native;
import native::forms;

fn grid(x: u32) → u32 {
    let mut total = 0;
    for i in (64: u64) { for k in (64: u64) { total := total + x; } }
    total
}
fn grid::native → Native(grid) { by read }
```

`by read` takes 11 s here. With `for i in n { for k in n { … } }` it takes 13 ms. `scripts/perf why grid::native FILE`:

| Loops | Time | Steps of the kernel |
|---|---|---|
| `n`, `n` | 13 ms | 126 thousand |
| 8, 8 | 26 ms | 193 thousand |
| 32, 32 | 1.2 s | 5.5 million |
| 1024, one loop | 1.1 s | 5.3 million |
| 64, 64 | 11 s | 52.7 million |

The elaborator takes the same 9 to 17 thousand steps for each. It is the kernel that runs the loops, when it checks the finished declaration: for a loop in a loop with 32 it opens `Loop::repeat` 1057 times, which is 32 · 33 + 1. The bound is a number that it knows, so it can always do one more round, and it does all of them before it compares.

`matmul_32` in `bench/programs` takes 6.5 s to read for this reason. SHA-256, AES and everything else with a fixed number of rounds pays for it as well, unless its loops are short.

*Where it came up:* a theorem about the time of `matmul_32` (`lib/std/cost/native`), which itself is checked in 0.2 s.

## Done when

`grid::native` takes about as long as with `n`. Either the statement that is compared gets its bound as a variable (the reader proves it for every bound and puts the number in at the end), or the kernel compares the two loops before it runs them.
