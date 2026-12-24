---
title: a ∈ xs for lists, sets and maps
status: open
labels: [frontend,syntax,notation,stdlib,lists,ergonomics]
area: language
created: 2026-08-20
updated: 2026-12-24
milestone: [none]
---

"`a` is in the list" is a statement that every library about lists needs. `∈` isn't read at all:

```heather
theorem t(xs: List<Nat>, h: 1 ∈ xs): 1 ∈ xs { h }
```

```
error: expected comma or closing delimiter, found `∈`
```

`Mem(1, xs)` in `lib/std/data/list/annotate.hthr` is the relation.

- `a ∈ xs` means the relation that the type on the right gives, by `as ∈` as other symbols do
  ([[append-and-other-operators-k1]]). Lists first, then sets and maps ([[view-class-and-syntax]]).
- The type of `a` comes from the list, so `1 ∈ xs` works for a list of words.
- It binds like `=`. "Not in" is `¬(a ∈ xs)`, or `a ∉ xs` if it turns up often.
- `∀ x ∈ xs, P(x)` and `∃ x ∈ xs, P(x)`, which is how it is mostly used.
- `ground` and `simp` know `a ∈ Cons(b, xs) ↔ a = b ∨ a ∈ xs` and `a ∈ xs ++ ys`.
- `if a ∈ xs`, where equality of the elements can be decided.

`a ∣ b` for "divides" is refused in the same way and could come with it.

## What is there (2026-12-24)

`x ∈ xs` is `Mem(x, xs)` for lists, `x ∉ xs` its negation, and `∀ x ∈ xs, P(x)` and `∃ x ∈ xs, P(x)` work ([[finite-set-notation]], [[bounded-forall]]). `a ∣ b` is there too.
Left are the rules for `ground` and `simp`, `if a ∈ xs`, and the theorems in `lib/std/data/list`.

## Done when

The theorem above checks, and `lib/std/data/list` states its theorems with `∈`.

The text before the move to K1: `git show legacy-final-2026-12:issues/list-membership-notation.md`.
