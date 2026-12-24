---
title: "Several structures of one kind on a type: find the monoid, and name the ring"
status: open
labels: [frontend,elaboration,design,traits,stdlib, lost-in-cutover]
area: language
milestone: [none]
created: 2026-08-07
updated: 2026-12-24
---

Many types have several structures of one kind. `Bool` is a monoid with "and", and with "or". `Nat` is one
with `+`, `*` and `max`. Minus and the design settled how classes treat this:

- `Monoid` and the like take the operation as an argument, `Monoid<A>(op)`, so the two are different and both
  can be instances.
- `Ring`, `Order` and the other classes with symbols have one instance for each type. A second ring is a
  named value, or gets a type of its own, as `SInt(n)` for signed words
  ([algebra-hierarchy-design.md](../docs/library/algebra-hierarchy-design.md)).

Three things are still clumsy.

**The monoid is passed by hand.** `mconcat<A>(op, m: Monoid<A>(op), xs)` asks for `m`, though
`Monoid<Bool>(and)` has only one instance. `sum_all` beside it finds it. All functions and laws of
`lib/std/algebra/algebra.hthr` should do that.

**The laws ask for the operation.** `mconcat_single(op, m, x)` proves `mconcat(op, m, [x]) = x`. The operation stands in the
goal already, so it should be `mconcat_single(x)`. A function keeps `op` as an argument, because its caller chooses.
A law about it takes it from the goal.

**`ring` at a second ring.** For numbers modulo `n`, the relation in the goal says which ring is meant. There is no way to name it
for `ring` yet.

`mconcat` is Haskell's word. `fold` would be plainer, but then the general fold needs another name. Decide
both at once.

## Done when

`mconcat(op, [x]) = x` is proved by a law with no arguments but `x`, and `by ring` proves `a + b ≡ b + a (mod n)`.

The text before the move to K1: `git show legacy-final-2026-12:issues/operation-indexed-classes.md`.

## From merged issues

- [[class-alias-roles]]: For two orders on one type, a name for the role would help: `RefinementOrder<A>` for a `Preorder<A>` that prints as `⊑`, and `PreferenceOrder<A>` for one that prints as `≽`. The name would only be another way to write the class, so all theorems still apply. Nobody has needed it yet.
- [[constraint-index-binder-introduction]]: A theorem about a class with an operation wants a symbol for it in its header, without repeating the type of the operation: `theorem merge_twice<A: Mergeable(same as ≈, merge as ⊔)>(state, incoming: A): …`. Minus agreed to this direction in September 2026. A name with `as` declares the operation; a plain name refers to one in scope, and an unknown plain name stays an error. Today `op as ∙` is read, and then `∙` is an unknown name.
- [[record-value-param-symbol]]: The same for records: `record Cayley<A>(op as ∙: A → A → A) { law: ∀ x, y: A, (x ∙ y) ∙ x = x ∙ (y ∙ x) }`. With `op(op(x, y), x)` written out it checks today.
