---
title: f * g and -f for functions
status: closed
labels: [k1,elaborator,notation]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`Deriv(d, λ x => f(x) * g(x), λ x => f(x) * q(x) + g(x) * p(x))` would read better as
`Deriv(d, f * g, f * q + g * p)`.

An operator at a function type `X → K`, where `K` has the operator and the function
type has no instance of its own, could be elaborated to exactly that lambda. The term
is then the same as today. An instance for functions would be different: `(f * g)(x)`
would have to be unfolded before it is `f(x) * g(x)`, and Mathlib states some of its
derivative rules twice because of that.

The previous toolchain also had `·` for an argument, `-f(·)` for `λ x => -f(x)`
([[argument-slot-sections]]). K1 doesn't have it: `twice(· + 2, 1)` says `unsolved hole`.

To discuss: one of the two, or both. Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-24: Built: `f * g`, `c * f`, `-f`, `f ^ n`, `f / 2` and `g ∘ f` are the lambda that one would have written. `·` doesn't come back. See `docs/language/calls-and-bundles-design.md`.
