---
title: "Round to odd: its laws, and rounding twice"
status: open
labels: [mathematics, floating-point, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-11-25
updated: 2026-12-23
---

Rounding to odd is what makes it safe to round twice: round to odd with two more bits of
precision, then to nearest, and you get the same as rounding to nearest at once (Boldo and
Melquiond). It is how a compiler can compute in a wide format and convert, and why P3109
offers `ToOdd`.

Today `round_odd` and `round_dir` (`lib/std/float/project.hthr`) are functions with no
theorem about their results.

1. **Bring back what was proved.** The result of `round_odd` is one of the two
   neighbours (`Format::round_odd_faithful`), an even result inside the range is exact
   (`Format::round_odd_even_exact`), and the same for rounding toward and away from zero
   (`round_dir_faithful`). Old file:
   `git show legacy-final-2026-12:lib/std/num/float/project.hthr`.
2. **Then the theorem on rounding twice**, which was never written. The formats are a
   narrow `F` and a wide `G` with two more fraction bits and a range that contains
   `F`'s. The odd rounding lands on a midpoint of `F` only when the value is that
   midpoint, because a midpoint of `F` is an even float of `G`, and
   `round_odd_even_exact` makes it exact.

Design: `docs/library/float-p3109-design.md` §6.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-double-rounding.md`.
