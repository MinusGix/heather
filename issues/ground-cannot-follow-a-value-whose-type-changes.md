---
title: `ground` can't follow a value whose type changes with an equation
status: open
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Since [the repair of `ground`](ground-gives-a-proof-that-the-kernel-refuses.md) the kernel no longer refuses these. `ground` says that it can't. Both are true.

```heather
import std::std;
import std::tactic::ground;

struct Ix(n: ℕ) { at: ℕ, inside: ∥at < n∥ }

// The test gives `j.at = i` a truth value. `i` is in the type of `k` too, through `m(i)`.
theorem a_place_with_two_names(m: ℕ → ℕ, i, n: ℕ, j: Ix(n), h: ∥j.at < m(i)∥, k: Ix(m(i)), e: (if j.at = i { None } else { Some(Ix { at: j.at, inside: h }) }) = Some(k)): k.at = j.at { by ground }

// The second branch can't be: `a < n` is known.
theorem a_branch_that_numbers_rule_out(n, a: ℕ, f: (k: ℕ) → ∥k < n∥ → ℕ, below: a < n): (if h: a < n { f(a, h) } else { 0 }) = f(a, below) { by ground }
```

- **The first** needs that an equation `j.at = i` is used in one direction, and that `i` in the type of `k` moves with it. With `b: ℕ` in the place of `j.at` it checks.
- **The second** has `a < n` and `n < a + 1` among its facts, and the goal is no comparison, so that nobody asks `omega`. `if h: a < n { by ground(h) } else { by omega }` checks.
