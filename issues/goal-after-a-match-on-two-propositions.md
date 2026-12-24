---
title: "After a `match`, the goal `a < b` prints as `#458.fst(Succ(a), b)`"
status: open
labels: [diagnostics,holes]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

import std::core;
    theorem m(P: Sort, a, b: ℕ, m: P ∨ P, h: a < b): a < b { match m { Inl(_) => ?x, Inr(_) => h } }

    goal: #458.fst(Succ(a), b)

It should print `a < b`, as it does before the `match`. `<=` on ℕ was unfolded to a part of a mutual definition that has no name. With goals of this kind about longer terms, `omega` in
the arm sometimes says "unsupported goal or hypothesis" too (seen in `lib/std/graph/dominator_tree.hthr`, no small example yet). A `have` before the `match` helps there.

## Done when

The hole in `m` shows `a < b`, and `omega` works in the arm of a `match` as it does before it.
