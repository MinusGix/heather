---
title: "`A × B` for `Pair<A, B>`"
status: open
labels: [syntax,notation]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A pair is written `(a, b)`, and its type `Pair<A, B>`. `×` is no token of any meaning: `fn p(x: ℕ × ℕ)` says "expected comma or closing delimiter, found `×`".
`Pair<` stands on about 2,000 lines of `lib/`. Mathematics writes `A × B`, and so do the other proof languages:

```heather
fn Vec::zip<A, B>(xs: Vec<A>, ys: Vec<B>) → Vec<Pair<A, B>>      // today
fn Vec::zip<A, B>(xs: Vec<A>, ys: Vec<B>) → Vec<A × B>           // with the sign
```

To decide first:

- Whether to have it at all. "One way to do a thing" means that `Pair<A, B>` goes away then, in goals too.
- `A × B × C` is `A × (B × C)`, as `(a, b, c)` is `(a, (b, c))`.
- Whether categories, groups and rings use the same sign for their products, by a function `as ×`, like `*` for matrices. A type and a group are different things, so
  their types decide which is meant.
- `Σ x: A, B(x)` stays, for a type that depends on the value.

## Done when

Minus has decided, and `A × B` checks and is what goals show, or this is closed with the reason.
