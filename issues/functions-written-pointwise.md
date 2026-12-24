---
title: f * g, -f and f ∘ g for functions
status: closed
labels: [k1,elaborator,notation]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

A rule about functions is easier to read without the points. Today the points must be written:

```heather
fn f(g, h: Rat → Rat) → Rat → Rat { g * h }      // `*` has no meaning on `Rat -> Rat`
```

`Deriv(d, λ x => f(x) * g(x), λ x => f(x) * q(x) + g(x) * p(x))` would be `Deriv(d, f * g, f * q + g * p)`.

## Decided by Minus, 2026-12-23

The design is part 2 of `docs/language/calls-and-bundles-design.md`.

- `f * g` at functions **is** the lambda `λ x => f(x) * g(x)`, the same term as today. The same for `+`, `-`, `%`, the
  prefix `-`, and a number in front: `c * f`.
- `g ∘ f` is `λ x => g(f(x))`.
- There is no instance for functions. With one, `(f * g)(x)` would have to be unfolded before it is `f(x) * g(x)`, and Mathlib
  states some of its rules twice because of that.
- `f <= g` and `f ≈ g` stay refused, since it isn't clear at which points they should hold.
- Goals print `f * g`.
- `·` for an argument, as in `-f(·)` or `twice(· + 2, 1)`, doesn't come back.

Tracked in `docs/library/surface-plan.md`.

## Done when

The function above checks, `f ∘ g` too, and the derivatives in `lib/std/analysis/calculus` are stated this way.

## Log

- 2026-12-24: Built as decided, with `f ^ n`, `f / 2` and a value on either side. The rules in `lib/std/analysis/calculus` are stated this way.
