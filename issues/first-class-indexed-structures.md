---
title: Values that carry a function together with its laws
status: open
labels: [design,traits,elaboration,frontend,mathematics]
area: mathematics
created: 2026-08-09
updated: 2026-12-23
---

`MonoidHom<A, B>(opA, opB, f)` is evidence about one known function `f`. That
is right for most theorems. Sometimes the function should be inside the value
instead: a list that holds two different homomorphisms, a function that picks
one, or the type `Hom(X, Y)` of a category.

A record does this today:

```heather
class Hm<A>(op: A → A → A, f: A → A) { map_op: (x, y: A) → f(op(x, y)) = op(f(x), f(y)) }
record SomeHm<A>(op: A → A → A) { map: A → A, laws: Hm<A>(op, map) }

fn two() → List<SomeHm<Nat>(add)> { [⟨λ x => x, hid()⟩, ⟨dbl, hd()⟩] }
theorem use(b: Bool, x: Nat): pick(b).map(x + x) = pick(b).map(x) + pick(b).map(x) {
    pick(b).laws.map_op(x, x)
}
```

`lib/std/category` does the same by hand: `SMap(A, B)` is a map between two
setoids together with its law, and `SetoidCat()` has these as its arrows.

## The question

Is writing this record by hand enough, or do so many users write it that the
language should offer it? Options: nothing new; a general "some `f` such that"
type; or a way to say, at a class, which arguments go inside.

Rules that any such feature must keep:

- Searching for an instance never picks the hidden function. The writer gives
  it, or an ordinary function chooses it.
- Leaving an argument out means "work it out". It doesn't mean "there is one".
- The laws have one definition, the class. No second `IsMonoidHom`.

## Done when

The hand-written packages in `lib/std/category` and one in the algebra library
are compared with what a feature would give, and the answer is written down.

Longer list of cases to try: `git show legacy-final-2026-12:issues/first-class-indexed-structures.md`.
