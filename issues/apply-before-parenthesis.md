---
title: "`apply (f(0));` is read as a call of `apply`"
status: open
labels: [syntax,tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`apply f(0);` works on the goal. With a parenthesis after `apply`, the same line is read as the old call `apply(…)`:

```
theorem a(x: ℕ, f: ∀ n: ℕ, n = 0 → x = n): x = 0 { apply (f(0)); Refl() }
error: tactic `apply` requires an expected type (e.g. `let h: P = apply();`)
```

That matters for what has to begin with a parenthesis, such as `apply (g ∘ f)(x);`, and the message doesn't say what to do.

`apply` before a space and a parenthesis, as a statement, can only be the tactic. The formatter has to keep that space then.

## Done when

The line above checks, or its message says to name the proof with a `have` first.
