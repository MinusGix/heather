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
  list. **Done**, and the class can ask for a length.
- A message that names the type: "`Bag<Nat>` has no list literal".

One lesson of the old design is worth keeping: a dictionary for each literal made long tables slow. Look up the
class once for each literal, and never for each element.

## Vectors and matrices

Minus, 2026-12-24, about `Vector::of([17, 19])`: "We should consider automatically turning list into vector as a possible way for inference to go, things would read more elegantly, similar to numbers?"

It works for `[A; n]`, `Vector<K, n>` and `Matrix<K, m, n>`:

```heather
fn orders → Matrix<Rat, 2, 2> { [[3, 2], [1, 4]] }

theorem coffee_and_cake: solve(orders, [17, 19]).finds([3, 4]) { Refl() }
```

The class says what a list has to fit, and an instance for sets says `fits := λ _ => Unit`:

```heather
class Operator::FromList.[u]<C: Sort(u), A: Sort>: Sort(max(1, u)) {
    fits: List<A> → Sort,
    from_list: (xs: List<A>) → fits(xs) → C
}

instance<K, n: ℕ> Operator::FromList<Vector<K, n>, K> { fits := λ numbers => len(numbers) = n, from_list := λ numbers size => Vector::of(numbers, size) }
```

The checker proves `fits` at the literal: it counts, or it asks `omega`, so that `[0, ..xs]` fits a `Vector<K, 5>` with `len(xs) = 4` in scope. If the number is wrong, it says "this list has 2 items, and `[Int; 3]` takes 3" at that row.

Open: `orders * [3, 4]` ([[numbers-in-a-factor-of-another-type]]), and goals that show the literal ([[goal-shows-a-literal-as-a-call]]).

## Done when

`a` and `b` check, and a `Bag` can be written as `[1, 2]` after one instance.

The text before the move to K1: `git show legacy-final-2026-12:issues/collection-literal-spread.md`.
