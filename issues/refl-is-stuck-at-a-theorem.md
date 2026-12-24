---
title: `Refl()` that is stuck at a theorem should say so
status: open
labels: [diagnostics,elaborator]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
theorem three: ∃ n: ℕ, n = 3 { ⟨3, Refl()⟩ }
theorem t: three.witness = 3 { Refl() }
```

> error: `Refl()` proves an equality only when both sides compute to the same value
> left: three.witness
> right: 3

A theorem is never opened, so this can't work, and with `fn three → ∃ n: ℕ, n = 3 { … }` it does. The message should say that:
"`three` is a theorem, so nobody can look inside it. If one computes with it, write it as an `fn`."

If the left side is longer, the theorem doesn't show. In [the fourth trial about matrices](../docs/library/matrices/4-spaces.hthr) a basis was first a theorem, and the message was about
`or_bit(Matrix::same_or_not(…, Linear::matrix(…, Quadratic::basis, Quadratic::basis), …)) == true`. The place where the computation is stuck is what helps.

The kernel before K1 had this ([[stuck-on-opaque-theorem-diagnostic]]).

## Done when

The program above gets a message that names `three` and says what to write.
