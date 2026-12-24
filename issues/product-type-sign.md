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

**Decided:** yes (Minus, 2026-12-24, question 416). `Pair<A, B>` goes away then, in goals too. The library changes with [the spelling pass](../docs/library/spelling-pass.md).

What goes with it:

- `A × B × C` is `A × (B × C)`, as `(a, b, c)` is `(a, (b, c))`.
- Whether categories, groups and rings use the same sign for their products, by a function `as ×`, like `*` for matrices. A type and a group are different things, so
  their types decide which is meant.
- `Σ x: A, B(x)` stays, for a type that depends on the value.

## What is there (2026-12-24)

- `A × B` is `Pair<A, B>`, the same type, and goals and messages show the sign. It binds as tightly as `*`, and to the right. `&mut A × B` lends the pair.
- `(a, b, c)` is `(a, (b, c))`, with and without a type that is expected. It was "unsupported expression" before. Patterns could do it already.
- `a × 4` for numbers is refused, and the message points at `*`.
- `crates/k1-cli/tests/pair_type.hthr` has all of this.

`heather fmt` leaves the spaces around `×` as they are, as for `∪` and the other signs. The sign has only this meaning: `as ×` for the products of groups or categories isn't built.
What is left is `lib/`, with the spelling pass.

## Done when

`A × B` checks and is what goals show, and nothing in `lib/` says `Pair<` any more.
