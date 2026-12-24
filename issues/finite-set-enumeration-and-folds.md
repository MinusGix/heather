---
title: Count and add up over finite sets, with any equality on elements
status: open
labels: [setoids,design,backlog]
area: mathematics
created: 2026-09-05
updated: 2026-12-23
---

The library has finite sets with two implementations: lists
(`lib/std/data/set/list_finite.hthr`) and trees (`tree_finite.hthr`). A theorem
written once for the class `FiniteSets` holds for both, and
`lib/std/data/set/transfer.hthr` moves sets between them. The class knows
members, union and image. It doesn't let you count, add up, or list.

## What is needed, when a client asks for it

- **Count and add up.** The length of a list with repeats isn't the size of
  the set. Either the function doesn't care about repeats (a maximum), or the
  list has none first. The statement should say which of the two is used, and
  that the answer is the same for both implementations.
  `lib/std/algebra/finite_fold.hthr` has the order part: a fold over a
  commutative operation gives the same for any order (`fold_perm`).
- **What it takes.** Removing repeats needs a test for equality of the
  elements. Only the functions that need it should ask for it.
- **Elements that count as equal without being the same**, such as `1/2` and
  `2/4` as unreduced fractions. Both implementations compare elements with
  `=`. Members, one-element sets and images would then be stated for a given
  relation, and the function of an image has to respect it.

## Controls

The raw length and the first element of a list are not functions of the set.
A theorem should say so for each.

## Not now

This area was paused in September 2026 until a real program needs it
([[relational-transfer-core]] has the decision). No syntax and no
module-sealing feature should be built for it alone.

Older notes: `docs/showcase/finite-set-client-design.md` and
`docs/showcase/three-small-transfer-experiences.md`. The clients in
`docs/showcase` that used these sets no longer check ([[showcases-check-again]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/finite-set-enumeration-and-folds.md`.
