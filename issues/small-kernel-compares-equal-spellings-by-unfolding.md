---
title: The small kernel unfolds two terms that are spelled the same, if one has a `Succ` or many parts
status: closed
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
- 2026-12-24: two proofs of the heap are lost to the small kernel by this, since `*` computes: `second_part` in `lib/std/memory/heap/same.hthr` and `three` in
  `examples.hthr`. With 5 million steps they don't finish, and before they did. The limit in `crates/k1-cli/tests/library.rs` went from 695 to 697. Each part of `second_part` finishes
  alone. All of them together in one `∃ … ∧ … ∧ …` have more than 32 nodes, and `64 * w` in it is then unfolded. `three` compares `512 * (3: u64).toNat()`, and I didn't find
  out more about it. When this is repaired, the limit should go back to 695 or lower.
- 2026-12-24: The look at the spelling now goes through all kinds of terms, up to 4,096 nodes, and happens for whole terms, too ([[small-kernel-opens-numbers-under-succ]]). `second_part` finishes in 5 million steps. `three` doesn't: it computes with a number in a word ([[small-kernel-doubles-its-work-with-each-bit]]).
- 2026-12-24: Another measure: the matrices as one block (`lib/std/linear`) replaced the ones that were functions. 21 names of `lib/std/linear` are new in `std.txt` with that, and `Rows::fill_rule` is gone. 8 of them are in the determinant and 5 in the product as a program, two files that weren't in the library.
