---
title: `rw(h)` doesn't find a premise that `rw(h(_, _))` finds
status: open
labels: [tactics,ergonomics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num;

theorem works(g: ℕ → ℕ, h: ∀ k: ℕ, 0 < k → g(k) = 3, k: ℕ, p: 0 < k): g(k) = 3 { rw(h(_, _)); Refl() }

theorem fails(g: ℕ → ℕ, h: ∀ k: ℕ, 0 < k → g(k) = 3, k: ℕ, p: 0 < k): g(k) = 3 { rw(h); Refl() }
```

    error: unsolved implicit

The message points at the whole theorem and doesn't say which premise is missing. `by rw(h)` says `rw rewrite step 1 left
residual g(k) == 3`.

It is the same with a rule about a proof in bars, `h: ∀ k < n, f(k, by omega) = 3`, if the goal is about `f(k, p)` with
`p: ∥k < n∥`: nothing in `p` gives the premise `k < n`. If the goal's proof was made from one without bars, the match finds it.
So `rw(h)` works for `h: ∀ i < len(xs), xs[i] = 3` and `xs[k]` with `k + 1 < len(xs)` in scope. `h: ∀ k: ℕ, ∀ p: ∥k < n∥, f(k, p) = 3` always works.

## Done when

`rw(h)` looks in scope for a premise that is still open after the match, as `_` does. If it finds none, the message
names the premise.
