---
title: "`(out: a, errors: b)`, a tuple whose parts have names"
status: open
labels: [syntax, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-sequencing]
---

Minus, 2026-12-24, about [the sketch of cat](../docs/library/cat-after.hthr): "the `was` inline named tuple syntax is mwah, beautiful tbh".

```heather
let was := (out: out.text, errors: errors.text);
let answer := cat(&mut disk, names, &mut out, &mut errors);

out.text = was.out ++ …
```

Today one writes a `let` for each, with names that have to differ from the variables (`shows`, `says`), or a struct for one use.

## What it means

- `(out: a, errors: b)` has the type `(out: Text, errors: Text)`. Two such types are the same if they have the same names and types in the same order.
- `was.out` takes a part. `let (out: o, errors: e) := was` and `let (o, e) := was` take it apart.
- **Underneath it is the pair** `(a, b)`, so everything that works for pairs works here, and nothing is declared. The names are known to the elaborator and shown in goals.
- As a result type: `fn split(xs) → (left: List<A>, right: List<A>)`. The old compiler had that ([[named-dependent-return-tuples]]).
- One part alone, `(out: a)`, isn't a tuple and is refused.

It should also be how a goal shows the variables of a loop, see [[proofs-that-follow-the-program]].

`f(a: x)` isn't a call with names: that is `f(a = x)`. So there is no second meaning to take care of.

## Done when

The three lines above check, a goal shows `was.out`, and the result type works.
