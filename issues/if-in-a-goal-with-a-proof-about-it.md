---
title: Splitting an if that a proof in the goal is about: K1 rejected declaration
status: open
labels: [tactics,diagnostics,proofs]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

A goal has an `if`, and a proof in the goal is about the same `if`. After splitting on its test, the kernel refuses the whole theorem:

```heather
import std::core;
import std::num;

theorem same<A>(n: ℕ, f: (k: ℕ) → k < n → A, p, j: ℕ, small: (if j = 0 { p } else { j }) < n): f(if j = 0 { p } else { j }, small) = f(if j = 0 { p } else { j }, small) {
    if first: j = 0 { Refl() } else { Refl() }
}
```

> K1 rejected declaration

The goal in each half has `p` or `j` in place of the `if`, and `small` still says `(if j = 0 { p } else { j }) < n`. The elaborator hands that on without looking, and the message names neither the `if` nor `small`.

Either `small` gets the new type too, as `match … generalizing (small)` does it, or the message says that `small` is in the way.

It came up in `det_equal_columns` of `lib/std/linear/determinant.hthr`. There I proved it for every `k` with `k = (if … )` instead, and then the `if` is in no proof.
