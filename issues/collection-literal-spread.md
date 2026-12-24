---
title: "List patterns, and [1, 2] at a type of one's own"
status: open
labels: [frontend, syntax, ergonomics, lost-in-cutover]
area: language
created: 2026-08-30
updated: 2026-12-24
milestone: [none]
---

Square brackets always make a `List`, and only `[]`, `Nil` and `Cons` take one apart:

```heather
import std::core; import std::num; import std::data;
fn a(xs: List<Nat>) → Nat { match xs { [x] => x, _ => 0 } }
fn b(xs: List<Nat>) → Nat { match xs { [] => 0, [x, ..rest] => x } }
```

```
error: this pattern takes a type with one constructor apart, and `List<Nat>` isn't one
```

`struct Bag<A> { items: List<A> }  def c: Bag<Nat> = [1, 2];` is a plain "type mismatch".

What works: `[1, 2, ..xs]` as an expression, which computes to `Cons(1, Cons(2, xs))`. The old checker had
the patterns too, and a class through which a library type could take `[…]`.

## Wanted

- `[x]`, `[x, y]` and `[x, ..rest]` as patterns of a list, nested too: `[[a, ..r], ..rest]`. They mean the same
  as `Cons` and `Nil`.
- `[..xs, 4]` as an expression is `xs ++ [4]`. Only useful with [[append-and-other-operators-k1]], so do it
  after that. As a pattern it stays refused.
- `[…]` at a type of one's own, such as a set, a map or a small vector, through a class with one function from a
  list. The length must be known to the class, for a type with a fixed size
  ([[methods-on-the-vector-type]]).
- A message that names the type: "`Bag<Nat>` has no list literal".

One lesson of the old design is worth keeping: a dictionary for each literal made long tables slow. Look up the
class once for each literal, and never for each element.

## Done when

`a` and `b` check, and a `Bag` can be written as `[1, 2]` after one instance.

The text before the move to K1: `git show legacy-final-2026-12:issues/collection-literal-spread.md`.
