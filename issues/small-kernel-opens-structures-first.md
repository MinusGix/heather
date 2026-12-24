---
title: `ring` on a structure costs the small kernel four times as much with each factor
status: closed
labels: [kernel,performance,tactics]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The small kernel compares two terms of a structure by comparing their fields, before it looks whether they are written the same or start with the same function
(`equal_inner` in `crates/k1/src/check.rs`, the arm for `Kind::Struct`). So `x * y` on a structure is always opened, and what is inside it as well. A proof by `ring`
compares the goal with the value of a polynomial, one operation at a time, and pays for it at each level:

```heather
theorem m3({ n: ℕ }, x0, x1, x2: Mod(n)): x0 * x1 * x2 = x0 * (x1 * x2) { by ring }
theorem m4({ n: ℕ }, x0, x1, x2, x3: Mod(n)): x0 * x1 * x2 * x3 = x0 * (x1 * (x2 * x3)) { by ring }
```

Steps of the small kernel for this theorem, found with `heather replay --partial --fuel`:

| Factors | `K: CommRing` | `Int` | `Mod(n)` |
| --- | --- | --- | --- |
| 3 | below 50 thousand | 50 to 100 thousand | 0.5 to 1 million |
| 4 | 50 to 100 thousand | 100 to 200 thousand | 1 to 5 million |
| 5 | 50 to 100 thousand | 200 to 500 thousand | 5 to 20 million |

The fast kernel takes 13 thousand steps for `Invertible::mul` in [units.hthr](../lib/std/number/units.hthr), and the small one more than 5 million.
23 general theorems in `lib/std/number` don't finish in the 5 million steps that `crates/k1-cli/tests/library.rs` gives them, and most of them use `ring` on `Mod(n)`. Its limit went from 187 to 216
unfinished proofs for that reason and for the closed computations there. Real numbers are a structure too, and their group in that test allows no unfinished proof.

Two ways, and either would do:

- **In the kernel**, compare the heads and arguments first when both sides start with the same function, and open them only if that fails.
- **In `ring`**, prove the equation once for any ring `K` and any elements, and apply it to the type at hand. Then only the statement is compared at `Mod(n)`, and not each step of the
  proof. That helps the fast kernel as well. [[ring-certificate-kernel-cost]] is about the same certificate.

## Done when

The three columns are about the same, and the limit in `library.rs` is down again.

## Log

- 2026-12-24: `lib/std/finite` and `lib/std/graph` have 80 more theorems that don't finish in 5 million steps, so the limit in `library.rs` is 296 now. 21 of them compute examples. The other 59 are about
  pairs, finite sets and tables, which are structures, and whose orders are instances made of smaller instances. With 100 million steps, 44 are left, 24 of them general, such as `List::has_row` (one induction and one
  `ground`) and `Flow::solve_le`. It isn't shown yet that opening structures first is the reason here too. `heather wire` on a file that imports `std::graph::graph`, and `heather replay --partial --json`, show the smallest ones.
- 2026-12-24: `lib/std/memory` has 71 more, nearly all about its hash tables, so the limit in `library.rs` is 366 now. With 100 million steps, 45 of the 71 are left, and 7 others appear: these use a definition that didn't finish before, so they weren't tried. A small one is `Table::count_put` in [hash_map.hthr](../lib/std/memory/hash_map.hthr). It says how many entries a table has after `put`, takes two cases and `omega`, and compares two tables that the small kernel opens.
- 2026-12-24: The tries, heaps and union-find with proofs as fields (`lib/std/data/{map,heap,uf}`) have 43 more, so the limit is 344. 19 of them compute examples. With 100 million steps 12 are left:
  `Trie::len_onto`, `get_leave`, `agree_remove` and `agree_insert` of `PriorityQueue`, and 8 in `uf`, four of which are its examples. Again the statements are about functions on structures that hold
  proofs. That those are opened first is still a guess for these.
- 2026-12-24: Both together, after the merge: 412. 366 with `lib/std/memory`, and 46 in `lib/std/data/{tree,map,heap,uf}`. `UnionFind::eight_elements` counts in the group of `std/cost` now, which has all steps.
- 2026-12-24: Fenwick trees and windows ([fenwick.hthr](../lib/std/data/tree/fenwick.hthr), [window.hthr](../lib/std/data/list/window.hthr)) have 13 more, and one in `leftist.hthr` is gone, so the limit is 424. In `fenwick.hthr` and its
  imports 22 don't finish in 5 million steps, and 3 don't in 100 million. So nearly all of these are only slow.
- 2026-12-24: Repaired in the kernel (`alike` in `crates/k1/src/check.rs`), and closed. The guess was right for `ring`, and only a part of the cause for the rest. All numbers are steps, counted for each
  declaration of `lib/std` on two branches (with the maps, and with `std::memory`), at most 5 million for each:
  - Comparing only *structures* by their arguments first finishes 12 and 11 more declarations. Doing it for **all calls**, also when a type or a number is compared, finishes 162 and 204 more. So what costs
    is unfolding any function whose arguments agree, and not only opening structures. No declaration that finished before is lost, and those that finish both times take 593 instead of 1136 million steps.
  - An attempt without a limit is slower: it is made again at each level of unfolding, so terms that differ cost too much. Two things repair that: two calls get only one attempt, and the attempts that fail share
    100,000 steps for each declaration, with 300 for each attempt after that. A fixed limit of 1,000 for each attempt left 14 more unfinished on the first branch, and didn't help `m5` below.
  - In `lib/x86`, `lib/native` and `lib/k1`, with 2 million steps for each of 15,997 declarations, 318 more finish and one doesn't any more: `Follows::set_rip`, which needs 2.07 instead of 1.46 million.
  - The growth test shows it on small programs: `rw inside a sum` takes a fifth of the steps, `signs in a sum` a quarter and `omega` less than half, and `omega` no longer grows too fast. `statements in a loop` pays
    for attempts that fail: 319 instead of 139 thousand steps for 40 statements, and 606 instead of 516 for 160. So it is the budget, and not worse growth.
  - It takes about 40 lines and not a few. The largest rise is `sat_none_fin` in `std::float::project`, from 87 to 758 thousand steps.

  | Factors | `Int` before | now | `Mod(n)` before | now |
  | --- | ---: | ---: | ---: | ---: |
  | 3 | 90,511 | 89,405 | 950,827 | 90,680 |
  | 4 | 186,367 | 183,699 | 3,546,072 | 141,089 |
  | 5 | 366,968 | 357,412 | 13,502,052 | 195,999 |

  | Theorem | before | now |
  | --- | ---: | ---: |
  | `Invertible::mul` | 34,227,642 | 161,017 |
  | `Flow::solve_le` | over 100 million | 16,463 |
  | `PriorityQueue::agree_remove` | over 100 million | 115,635 |
  | `PriorityQueue::agree_insert` | over 100 million | 2,638,109 |
  | `PriorityQueue::get_leave` | over 100 million | 3,699,629 |
  | `Trie::len_onto` | 7,154,196 | 996,863 |
  | `List::has_row` | over 100 million | 90,546,800 |

  The limits in `library.rs` are 231 now (424 before) and 21 for `std/cost` (29). What is left is mostly numbers and words that compute, the certificates
  of `bv_decide`, and the equations in [[small-kernel-repeats-shared-terms]].
