---
title: `rw` with a rule whose default argument depends on the place: "unsolved implicit"
status: open
labels: [tactics,rw,ergonomics]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num;

fn place(n, i: ℕ, low: i < n) → ℕ { i }

theorem swap(n, i, k: ℕ, same: i = k, low: i < n, other: k < n := by omega): place(n, i, low) = place(n, k, other) { same }

theorem by_rw(n, i, k: ℕ, same: i = k, low: i < n): place(n, i, low) = k { rw(swap(n, i, k, same, low)); Refl() }

theorem by_rw_open(n, i, k: ℕ, same: i = k, low: i < n): place(n, i, low) = k { rw(swap(same := same)); Refl() }
```

`by_rw` checks. `by_rw_open` says

> error: unsolved implicit

at the whole theorem. `n`, `i`, `k` and `low` are found where the rule fits. `other` has a default, `by omega`, and that can only run once `n` and `k` are known. After the place is found, nobody runs it.

This is the usual form for theorems about `A[i, j]` or `xs[i]` at two places, such as `Matrix::same_row` in `lib/std/linear/matrix.hthr`, since the second place needs a proof of its own that it is inside.

**Workaround**: give the other arguments too, or `other := …`.

**Done when** `by_rw_open` checks, and a default that can't be proved gives its own message at the `rw`.
