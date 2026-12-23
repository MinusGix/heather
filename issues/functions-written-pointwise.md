---
title: f * g and -f for functions
status: open
labels: [k1,elaborator,notation]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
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

- 2026-12-23: Designed in `docs/language/calls-and-bundles-design.md` §2, with a
  prototype on the branch `claude/design-calls`. `f * g` gives the same kernel term
  as the lambda. It recommends not to bring `·` back. Decisions 4 to 7 there are open.
