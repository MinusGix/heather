---
title: The small kernel opens equal numbers when they stand under `Succ`
status: open
labels: [kernel,performance]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Before the small kernel evaluates two terms, it looks whether they are written the same (`same_argument` in `crates/k1/src/check.rs`). That look goes through applications, functions and function types. At a `Succ` it says no, even when both sides are the same.

`a < b` is `Succ(a) <= b`, so this happens for each `<` that is compared with another spelling of itself. If `a` is the number in a word, the kernel then opens the word, bit after bit:

```heather
theorem in_page(b: u64, page: Nat, low: (b >> 9).toNat() < page): b.toNat() < 512 * page { by omega }
```

The fast kernel takes no time for this. The small one doesn't finish it in 5 million steps, and the comparison where it stops is `Succ((b >> 9).toNat())` with itself.

**One line repairs it**, beside the arm for `App`, `Lam` and `Pi`:

```rust
(Succ(x), Succ(y)) => todo.push((x, y)),
```

Measured with that line in a build that wasn't committed, on master 851b337c6 with the heap, and 5 million steps for each theorem:

| Unfinished in `lib/std` | Today | With the line |
| --- | --- | --- |
| `std/memory/heap` | 134 | 92 |
| the rest | 521 | 488 |

21 of the 33 others are about words, in `std/data/bitvec`. The theorem `t` about `a < 0xffffffff` in [[small-kernel-opens-structures-first]] doesn't finish with the line either, so that has another cause.

The line isn't in, because the kernels belong to the kernel review ([parallel-work.md](../docs/infrastructure/parallel-work.md)). It only looks, as the other arms do: it answers yes where both sides are written the same, and otherwise the comparison goes on as before.

**What the other 92 in the heap need** isn't known yet. They compute with words. With 100 million steps instead of 5, the examples of the heap with all they import have 131 unfinished instead of 155 (without the line).

## Done when

`in_page` stands in [shifts.hthr](../crates/k1-cli/tests/shifts.hthr) and finishes in 200 thousand steps, and the limit in [library.rs](../crates/k1-cli/tests/library.rs) is down to what is measured then.
