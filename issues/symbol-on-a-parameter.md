---
title: A symbol for an operation that is a parameter: op as ⋄
status: open
labels: [syntax,elaborator,notation,lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A theorem about any operation has to write it as a call:

```heather
theorem fold_append<A>({ op: A → A → A }, laws: Monoid<A>(op), xs, ys: List<A>): op(xs.sum(op), ys.sum(op)) = (xs ++ ys).sum(op)
```

With a symbol that belongs to the parameter it reads as in a book:

```heather
theorem fold_append<A>({ op as ⋄: A → A → A }, laws: Monoid<A>(op), xs, ys: List<A>): xs.sum(op) ⋄ ys.sum(op) = (xs ++ ys).sum(op)
```

The library before K1 had this ([[binder-symbol-as-notation]]). Today the parser reads `op as +: …` on a parameter, and the elaborator refuses it: "`as +` has no
meaning here". A field of a class and a function can have a symbol already.

A class with a symbol isn't enough. The same numbers have `+`, `max` and `gcd`, so `Monoid<A>(op)` is about the operation and not about the type.

Which symbol: `∘` is composition of functions. `∙` parses, but looks like `·`, the hole in `(· + 1)`. `⋄` is free, and
Minus agreed on 2026-12-24 (question 410 in [the surface plan](../docs/library/surface-plan.md)).

[The segment tree](../docs/library/seg-tree-after.hthr) shows what it is for. About 26 laws in 13 files of `lib/std` spell out `op(op(x, y), z) = op(x, op(y, z))`.

## Done when

`op as ⋄` works on a parameter of a function, a theorem, a class and a namespace, for `⋄` and for the operators that classes can have. Goals print the symbol.
