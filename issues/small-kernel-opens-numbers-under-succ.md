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

**One line would repair it**, beside the arm for `App`, `Lam` and `Pi`:

```rust
(Succ(x), Succ(y)) => todo.push((x, y)),
```

Measured with that line in a build that wasn't committed, on master 851b337c6 with the heap, and 5 million steps for each theorem:

| Unfinished in `lib/std` | Today | With the line |
| --- | --- | --- |
| `std/memory/heap` | 134 | 92 |
| the rest | 521 | 488 |

Later on the same day, with blocks of more than a page, a second row of bits and the hash table in `std/memory/store`, it is 247 for the heap and 111 for that table. I didn't measure these with the line.

21 of the 33 others are about words, in `std/data/bitvec`. The theorem `t` about `a < 0xffffffff` in [[small-kernel-opens-structures-first]] doesn't finish with the line either, so that has another cause.

The line isn't in. The kernels belong to the kernel review ([parallel-work.md](../docs/infrastructure/parallel-work.md)), and the small one was to get no shortcuts. [Question 101](../docs/questions.md) is whether it may have one: to compare the arguments of two calls before it unfolds them. That exception (commit 37dec1382 on `claude/nice-einstein-bw01bs`) covers most of this as well. Measured on the examples of the heap with all they import, 4740 declarations:

| Kernel | Unfinished |
| --- | --- |
| today | 154 |
| with the line above | 105 |
| with the exception of question 101 | 91 |

With the exception, `in_page` finishes. The same theorem with `b >> 9 < count` on words, which is `in_memory` in [pages.hthr](../lib/std/memory/heap/pages.hthr), finishes only with the line. So if the answer to question 101 is yes, see whether the exception can look under `Succ` too.

**What the other 92 in the heap need** isn't known yet. They compute with words. With 100 million steps instead of 5, the examples of the heap with all they import have 131 unfinished instead of 155 (without the line).

## Done when

`in_page` and `in_memory` stand in [shifts.hthr](../crates/k1-cli/tests/shifts.hthr) and finish in 200 thousand steps, and the limit in [library.rs](../crates/k1-cli/tests/library.rs) is down to what is measured then.
