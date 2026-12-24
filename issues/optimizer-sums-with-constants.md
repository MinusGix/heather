---
title: Four constants added to a word are too much for the optimizer
status: closed
labels: [native,optimizer,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn four(x: u64) → u64 { x + 1 + 2 + 3 + 4 }
```

`heather build --export four` says that the kernel needs more than 100 million steps to run the compiler, and "Split the function into shorter ones". It is as short as that.

## Repaired

`four` takes 0.5 million steps, and a sum with 16 numbers 1.4. [Section 9 of the design](../docs/native/compiler-design.md#the-graph) says how. In short:

1. A rule that saves an operation puts its new side in the place of the operation, so there is one way to write a sum. A rule that only moves a constant does this where it makes the code cheaper.
2. The rules see a constant only as that constant. Two sessions found this one on the same day, so the change that stood here is in the optimizer now, in nearly the same words.
3. `x - c` is `x + (0 - c)`, so three rules about differences could go.

| Millions of steps | Before | Now |
| --- | --- | --- |
| `x + 1 + 2 + 3 + 4` | over 183 | 0.5 |
| `392 + 18 * (1 + (p >> 6)) + (x + 1)` after `p < 32` | over 184 | 0.6 |
| `5 + (4 + (3 + (2 + (1 + (p >> 6)))))` after `p < 100000` | over 187 | 0.7 |
| `take` of the heap, the whole compiler | over 180 | 71 |
| `give` | over 180 | 44 |
| `Pages::new` | over 180 | 35 |

`optimizer_grows_in_line.rs` in `crates/k1-bench/tests` counts the steps for 20 kinds of rows, one of them with numbers that are known late.
