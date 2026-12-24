---
title: A symbol for an operation that is a parameter: op as ⋄
status: closed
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

The library before K1 had this ([[binder-symbol-as-notation]]). Until 2026-12-24 the parser read `op as +: …` on a parameter, and it was refused. A field of a class and a function had symbols already.

A class with a symbol isn't enough. The same numbers have `+`, `max` and `gcd`, so `Monoid<A>(op)` is about the operation and not about the type.

Which symbol: `∘` is composition of functions. `∙` parses, but looks like `·`, the hole in `(· + 1)`. `⋄` is free, and
Minus agreed on 2026-12-24 (question 410 in [the surface plan](../docs/library/surface-plan.md)).

[The segment tree](../docs/library/seg-tree-after.hthr) shows what it is for. About 26 laws in 13 files of `lib/std` spell out `op(op(x, y), z) = op(x, op(y, z))`.

## Done when

`op as ⋄` works on a parameter of a function, a theorem, a class and a namespace, for `⋄` and for the operators that classes can have. Goals print the symbol.

## Log

- 2026-12-24: Built. `op as ⋄` works on the parameters of functions, theorems, classes, types and namespaces. `x ⋄ y` is `op(x, y)` to
  everything that reads the source, and goals and errors print `⋄`. It binds like `+`. The two values can have two types.
  - The operators that classes can have (`+ - * / % < <= ≈ ∣`, and `-x`) work too, for the type of the parameter. So `rel as ≈` gives
    `x ⋄ y ≈ y ⋄ x`, and `n + 1` beside `add as +: A → A → A` stays about `Nat`.
  - In `lib/std`, the laws of `Monoid`, `Pcm`, the folds and the segment tree are written so, in seven files. The terms are the same.
  - Not done: `(· ⋄ x)`, and a symbol on the name of a `λ`. The statement of a theorem in another file prints with `op(x, y)` when one hovers over it.
