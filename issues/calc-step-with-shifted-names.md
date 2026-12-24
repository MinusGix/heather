---
title: `in calc step` shows the step with the names of other variables
status: open
labels: [bug,diagnostics,calc]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

An error inside of a `λ` in a `calc` step names the step with the wrong variables:

```heather
import std::core;

theorem t(a, b, c: ℕ, f: (∀ x, y: ℕ, x = y) → a = b): a = b { calc { a = b := f(λ x y => ?x), } }
```

> unsolved hole `?x`
> goal: x == y
> …
> in calc step 1: c == f

The step is `a == b`. Two `λ` variables are open at the error, and the names in the step are off by those two: the step is printed with the names at the error, not with those at the `calc`.

With sums it's worse, since `K.sum_congr(n, λ i small => ?x)` is the usual step there. `det(A) ≈ …` came out as `det(Matrix::without_row(d, inverse, |n| d.entry(n, 0) * small, …)) ≈ (-p.one) ^ inverse * …`.

**Done when** the example says `in calc step 1: a == b`, and a test has it.
