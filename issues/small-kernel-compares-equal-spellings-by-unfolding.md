---
title: The small kernel unfolds two terms that are spelled the same, if one has a `Succ` or many parts
status: open
labels: [kernel, performance]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Before it unfolds anything, `crates/k1` compares how two terms are spelled (`same_argument` in
`check.rs`). It stops at `Succ`, and after 32 nodes. Then it evaluates both terms, though they are the
same. With `200 * x` in them that is 200 nested recursors, and the declaration is refused with `Depth`.

Both cases, from proofs that `omega` makes when it uses the `*` that computes:

- `Succ(200 * x + 300 * x) = 1 + (200 * x + 300 * x)` against itself.
- A sum of six terms with `256 * x` in it against itself.

As an experiment, one line for `Succ` in `same_argument` repaired the first (3 of 5 failing tests of
`crates/k1-omega`). It isn't in any branch. `omega` goes around both: inside its proofs the product
doesn't compute ([[nat-times-sealed-in-refl]]).

A proof that isn't from `omega` can still meet this. It matters for question 101 in
[questions](../docs/questions.md), whether the small kernel may have a shortcut: this one exists
already, and only stops early.

Related: [[small-kernel-repeats-shared-terms]].

## Log

- 2026-12-24: found while `*` on `ℕ` became one product.
