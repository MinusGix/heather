---
title: `fn ℕ::twice(n: ℕ)` is accepted and never found as `n.twice()`
status: open
labels: [syntax,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`ℕ` is the same as `Nat` where a type is written, but not in the name of a function:

```heather
import std::std;
fn ℕ::twice(n: ℕ) → ℕ { n + n }
theorem t(n: ℕ): n.twice() = n + n { Refl() }
```

> unknown field or method `twice` on `Nat`

The function has the name `ℕ::twice`, in a namespace that nothing looks into. With `fn Nat::twice` it works.
`scripts/respell` writes `ℕ` in types only, so `lib/` isn't affected, but whoever learned `ℕ` from goals will write it here.

## Done when

`fn ℕ::twice` declares `Nat::twice`, and the same for `ℤ`, `ℚ`, `ℝ` and `namespace ℕ { … }`.
