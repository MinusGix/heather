---
title: After `have ⟨j, hj⟩ := h;`, `omega` refuses an order goal on Nat
status: open
labels: [tactics,omega,elaborator]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem opened(a, b: ℕ, h: ∃ j: ℕ, b = a + j): a <= b { have ⟨j, hj⟩ := h; by omega }
// omega: unsupported goal or hypothesis (expected linear Nat arithmetic)
```

With `?g` in place of `by omega`, the goal is shown as `#448.fst(a, b)`: the destructuring opened `a <= b`, and `omega` no longer knows it. `let ⟨j, hj⟩ := h;` does the same. The way around is a `have` with the goal's own statement, or to take `j` as `h.witness`. It happens in most proofs that start from "`d` divides `n`, so `n = d * k`".

## Done when

`opened` checks, and `?goal` after such a `have` shows the goal as it was written.
