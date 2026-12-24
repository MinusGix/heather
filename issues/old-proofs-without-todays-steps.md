---
title: Old proofs of the library get shorter with the steps that Heather has today
status: open
labels: [library,proofs]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Most long proofs in `lib/` were written before the steps that would make them short. [The count](../docs/metaprogramming/tactics-in-heather-design.md#11-the-count) took 30 of the 1046 proofs
with more than ten lines, by a fixed rule. 23 of them get shorter with what Heather has today: 504 lines become 367, without the one that needs a new solver.

What helped, with the name of a proof that shows it:

- **`match h: e` and `if h: c` take their step in the goal.** One doesn't write the statement down a second time to split on something in it (`early_is` in `lib/native/optimize/walk.hthr`, 33 → 23).
- **`match (xs, i) { … }`** with a call of the theorem itself, for nested matches with `with (ih)` (`word_at_or_at_other` in `lib/std/data/set/bitset.hthr`, 19 → 9).
- **`by linarith` reads `iLe` and `rLe` too,** the older words for `<=` on `Int` and `Rat` (`series_tail` in `lib/std/float/series.hthr`, 18 → 9, and `eft_guard_minus` in `lib/std/float/eft.hthr`, 26 → 14).
- **`by omega` in the place of an argument,** and not a `let` or a lemma for each bound (`part_frames` in `lib/std/sys/machine/part.hthr`, 16 → 10).
- **`by ground` for `&&`,** and not `Bool::and_true_iff` in both directions (`Regex::ascii_denotes` in `lib/std/text/regex/utf8.hthr`, 11 → 6).
- **One lemma for "both writes leave this alone",** used in each case (`both_right` in `lib/std/memory/heap/right.hthr`, 30 → 22).

The count also found what stands in the way: [[ground-applies-a-number]], [[ground-premises-that-are-true]] and [[wrong-refl-in-an-applied-call]].

A `rw` that an `if` or a `match` has already done fails today, which is right, but it makes the first attempt look wrong. Take it away.

## Where the 23 are

| Proofs | |
|---|---|
| `new_forest` (cost/union_find), `first_from_first` (data/bitvec/single), `word_at_or_at_other` (data/set/bitset), `first_at_least_split` (data/tree/eytzinger), `unlink` (data/uf/classes), `eft_guard_minus` (float/eft), `series_tail` (float/series), `part_frames` (sys/machine/part), `ascii_denotes` (text/regex/utf8) | In the library since 2026-12-24. The files have 60 lines less |
| `fold_prepend` (algebra/finite_fold), `right_place` (sys/regalloc) | Wait for the branches `claude/design-notation` and `claude/optimistic-darwin-xs3q6g`, which change these files |
| Two in `lib/std/memory`, two in `lib/std/number` | Left to the threads that work there |
| Those in `lib/native` | Left to those who write the compiler |
| `items_merge` (finite/examples) | Needs a new solver, *products*: two products are equal if each factor occurs equally often, here for the sum of multisets ([the design](../docs/metaprogramming/tactics-in-heather-design.md)) |

Where to begin: files whose authors aren't working on them, with the longest proofs first. `lib/native` belongs to those who write the compiler.

## Done when

Each file of `lib/std` was read once with this list. Another count of 30 by the same rule then says what is still missing.
