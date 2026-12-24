---
title: rw in a hypothesis whose type was found: a hidden proof stays behind
status: open
labels: [tactics,proofs]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`rw(…) in h` breaks the theorem if the type of `h` was found and not written:

```heather
import std::core;
import std::num;

theorem in_front({ i, m, n: ℕ }, low: i < m): i < m + n { by omega }

fn total(n: ℕ, f: (i: ℕ) → i < n → ℕ) → ℕ { match n { 0 => 0, m + 1 with (before) => before(λ i low => f(i, by omega)) + f(m, by omega) } }

theorem less(m, n: ℕ, f: (i: ℕ) → i < m + n → ℕ): total(m, λ i low => f(i, in_front(low))) = total(m, λ i low => f(i, in_front(low))) { Refl() }

theorem found(a, b, n: ℕ, f: ℕ → ℕ, parts: a + b = n): a <= n {
    have few := less(a, b, λ i _ => f(i));
    rw(parts) in few;
    by omega
}
```

> tactic kernel: Mismatch

at `by omega`, or "K1 rejected declaration" if the proof goes on with something else. With the type written, `have few: total(a, λ i _ => f(i)) = … := less(…);`, it checks.

The type that is found is `total(a, λ i low => (λ i _ => f(i))(i, in_front(low)))`, where the inner λ takes a proof of `i < a + b`. `rw` changes that to `i < n`, and `in_front(low)` still proves `i < a + b`. A goal
shows `total(a, λ i _ => f(i))`, so nobody sees where `a + b` is.

Applying the inner λ first would do: then the proof is gone, and there is nothing to change. If something is left where a proof would have to change, the message is the one that a goal has, "`p` in the goal is about `i`, and would have to change too".
