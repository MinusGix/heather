---
title: `ring` on a structure costs the small kernel four times as much with each factor
status: open
labels: [kernel,performance,tactics]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-29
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
- 2026-12-24: the real numbers (`CReal`, a structure of a sequence and a proof) got around this without a change to `ring` or the kernel, and their group still allows no unfinished proof.
  The four facts that helped, in [creal/field.hthr](../lib/std/num/creal/field.hthr) and [approx.hthr](../lib/std/analysis/functions/approx.hthr):
  - The instance comes out of a theorem, `inst fn CReal::field → OrderedField<CReal> { CReal::operations.field }`. A theorem isn't opened, so `x + y` stays `x + y`. The equations with the
    operations that compute are other fields of the same theorem. Proofs about `pi` went from more than 150 million steps to less than 10. This may help `Mod(n)`, where nothing evaluates in the general theorems.
  - A general theorem about any ordered field, used at an instance that *can* be opened, doesn't help: the statement alone took more than 20 million steps.
  - `exp`, `log` and the others are taken out of an existence theorem in the same way.
  - A function returns a number together with its proof, `∃ r: Rat, |x - ofRat(r)| <= ofRat(e)`. Then no theorem has to compare the number with its unfolded definition.
- 2026-12-24: The tries, heaps and union-find with proofs as fields (`lib/std/data/{map,heap,uf}`) have 43 more, so the limit is 344. 19 of them compute examples. With 100 million steps 12 are left:
  `Trie::len_onto`, `get_leave`, `agree_remove` and `agree_insert` of `PriorityQueue`, and 8 in `uf`, four of which are its examples. Again the statements are about functions on structures that hold
  proofs. That those are opened first is still a guess for these.
- 2026-12-24: Both together, after the merge: 412. 366 with `lib/std/memory`, and 46 in `lib/std/data/{tree,map,heap,uf}`. `UnionFind::eight_elements` counts in the group of `std/cost` now, which has all steps.
- 2026-12-24: Fenwick trees and windows ([fenwick.hthr](../lib/std/data/tree/fenwick.hthr), [window.hthr](../lib/std/data/list/window.hthr)) have 13 more, and one in `leftist.hthr` is gone, so the limit is 424. In `fenwick.hthr` and its
  imports 22 don't finish in 5 million steps, and 3 don't in 100 million. So nearly all of these are only slow.
- 2026-12-24: The UTF-8 check has 28 more and the edit distance 20 ([edit_distance.hthr](../lib/std/text/edit_distance.hthr), [edit_row.hthr](../lib/std/text/edit_row.hthr), [edit_row_is.hthr](../lib/std/text/edit_row_is.hthr)), so the limit is 472. Most of
  the 20 are not only slow: with 100 million steps 16 are left, among them the program `EditRow::distance` itself and not just proofs about it. The others are the example `kitten`, the equations of the three loops, `entry_is`, and all ten in
  `edit_row_is.hthr`. For the UTF-8 files the run with 100 million steps was killed at its memory or time limit, so nothing is known there.
  Here the reason isn't structures. This small theorem doesn't finish either, and with `100` in place of `0xffffffff` a sum of two words does:

  ```heather
  import std::word; import std::num; import std::num::facts; import std::data::list::list;
  theorem t(a: u32, h: a.toNat() < 0xffffffff): (a + 1).toNat() = a.toNat() + 1 { by omega }
  ```

  `b <= a` and `a < 0xffffffff` give `b < 0xffffffff` without trouble, so it is the remainder by `2^32` in the sum of words that is likely counted in unary. A loop that reads and writes `r[j + 1]` with `j: u64` has the same trouble.
- 2026-12-24: The balanced tree with summaries and the interval tree have 5 more, and 2 in `wbtree.hthr` are gone, so the limit is 525. With 100 million steps 4 of the 5 finish. The other is `clear_of_iff` in
  [regalloc.hthr](../lib/std/sys/regalloc.hthr), an induction whose cases are lemmas about `SummaryMap`, a structure with proofs and three instances. A proof by `ground` over the opened definitions of a tree (`Tree::shrunk_remove`) didn't
  finish either, until its cases were lemmas about sizes that `omega` proves.
- 2026-12-24: What each of the two ways is worth, for two of the theorems about `Mod(n)`, `Invertible::mul` and `Invertible::cancel`. The small kernel finishes with this many steps, up to the next power of two:

  | | `ring` at `Mod(n)`, as now | the same, proved for any ring and then applied |
  | --- | --- | --- |
  | both theorems | 67 million | 4.2 million |
  | `a * b * c * d * e = a * (b * (c * (d * e)))` | 16.8 million | below 0.8 |
  | with six factors | 67 million | 3.2 million |

  The fast kernel takes 13 thousand steps for each of the two, and about 2400 more for each factor. So the cause is only in how the small kernel opens structures. A change in `ring` makes it 15 to 20 times
  faster, but it still grows, since the statement alone is opened in the same way (eight factors: more than 13 million). Only the change in the kernel ends the growth.
  Cheaper normal forms ([[ring-certificate-kernel-cost]]) don't help here: the same 522 proofs of the group `std` are unfinished with and without them.
- 2026-12-24: The heap in `lib/std/memory/heap` has 134 more. There the reason is another one: [[small-kernel-opens-numbers-under-succ]].
- 2026-12-24: The same happens to types. `rigid_inner` works out both sides before it looks whether they are written the same, and the type of `UfImage(u)` or `CCEffect(s, t, …)` is a large structure. Arguments and the ends of
  equations have the shortcut already (`same_argument`). It matters more since a block is `(λ x: T. λ _: Unit. x)(value)(lets)`: the value is compared with `T`, and then `T` with what is expected. `cc_rounds_effect`, `union_keeps`
  and `safe_call_bind` take twice the steps for that, and don't finish in 5 million any more.
- 2026-12-24: Kruskal's algorithm on the graphs of `lib/std/graph` has 19, and 5 about the old one are gone, so the limit is 1122. 5 of the 19 compute the example with four towns. With 100 million steps 9 of the other 14 finish.
  These don't: `spanning_forest_spans`, `total_forest`, `spanning_forest_least` and `spanning_forest_size` in [kruskal.hthr](../lib/std/graph/kruskal.hthr), and `ways_right` in [ways.hthr](../lib/std/graph/ways.hthr). They use
  theorems about `f.graph(nodes)` for `g.spanning_forest()`, which unfolds to it, and a graph is a structure of sets of pairs. The theorem about lists that they rest on, `Link::take_least`, finishes. Two things helped:
  - The first version sorted the edges as a finite set of `(cost, (a, b))`. That one line, `Weighted::links`, didn't finish with 100 million steps, and it does now that the edges are sorted by a relation on them.
  - `Link::swap` gives a structure that holds proofs. As a `fn` it was opened, and `take_least` didn't finish. As a `theorem` it isn't, and it does.
- 2026-12-24: The growth test has `signs of quotients` (`0 < e / 2 / 2 / …` over any `OrderedField`) under this issue now: twice the size takes 6.2 times the steps. Before, the largest size stopped at the limit of 10 million, which hid it. I haven't looked whether structures are the reason.
- 2026-12-28: Added projection- and recursor-aware head congruence (`same_calls`) to `crates/k1/src/check.rs` before `Pi`/`Sigma`/`Struct` eta and `rigid_inner`, and stepped `StructProj` redexes in `crates/k1-arena/src/calls.rs`. `OrderedField<CReal>` is now transparent with `CReal::ops` removed (`mathematics_in_the_small_kernel` finishes all 7,086 declarations with 0 unfinished), and `unfinished/std.txt` dropped from 1,085 entries to 737 (at the 4M write threshold; 721 at 5M, including newly unlocked `std::world` / `std::memory` proofs whose dependencies now finish). Remaining entries are dominated by unary word arithmetic (`2^64`) and proof fields carried by definitions (`issues/proofs-in-definitions-as-theorems.md`).
- 2026-12-29: A library client on the JavaScript branch shows another cost of reducing projections. With the kernel at `4fba1abca`, the proof of `ReadPair::strict_ne` from `9de72315e` reaches the default 100-million-step limit when the two read trees are compared underneath `.as_operand().read().run(s)`. So does `ValueRewrite::strict_ne`. The fast kernel finishes both. Naming the relation `Operand::ReadEq` lets the latter finish. Taking the two equations of actions as inputs to `ReadRule::respects` lets both finish by checking those equations before projecting the run. See [the proof](../examples/javascript/contexts.hthr) and [the two arguments](../examples/javascript/traversal.hthr).
