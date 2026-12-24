---
title: Carry operations and theorems from one representation to another
status: open
labels: [stdlib,relations,transfer,design]
area: mathematics
created: 2026-09-04
updated: 2026-12-23
---

One mathematical thing often has two representations: a fraction before and
after reducing it, a set as a list or as a tree, a real number as a sequence or
as a cut, the source and the compiled code of a function. A theorem proved for
one should carry over to the other without a second proof.

## What is there

- `Respectful(R, S)(f, g)` in `lib/std/core/relation/props.hthr`: related
  inputs give related outputs, also between two different types, with the
  rules for identity, application and composition.
- `Equivalence`, `Pullback` and `pullback_equivalence` beside it.
- `Rat` as unreduced fractions, with `≈` and operations that respect it.
- Finite sets with two implementations and maps between them
  (`lib/std/data/set/transfer.hthr`).

## What is missing

- Rules for pairs, for lists with `map`, and for functions of several
  arguments.
- Rules for "for all" and "there is". They need to say how much of the other
  side the relation covers. A partial match carries over only part of a
  theorem.
- Functions that respect a relation as values of their own, compared point by
  point, with the laws for composition. `lib/std/category/category.hthr` has
  this as `SMap` and `SetoidCat`; the algebra library can't use it yet.
- Subtypes: lift `+` to the positive numbers from a proof that they are closed
  under it, and get the laws of a semigroup with it. The old library had
  `lift_binary` for this (`git show legacy-final-2026-12:lib/lang/subtype.hthr`).
  It has to say what happens to the proof inside the value: hidden, or ignored
  by the relation.
- Types that depend on a value. If `xs` and `ys` have the same members, an
  element of `xs` with its membership proof moves to `ys`. The old showcase
  `docs/showcase/element_transport.hthr` proves this for one case.

The tactics that find such proofs are [[setoid-auto-lifting]] and
[[relational-rewrite-controls]].

## Decided (2026-09-05): paused until a client needs it

That more could be built here is no reason to build it. Come back when a real program or theory has to compare two
representations. Write down then: the operation, the relation, what must stay
visible, today's proof by hand, and what counts as better. Unreduced fractions
were such a client in October 2026 and needed no new machinery. The likely
next ones are two forms of the reals ([[real-presentation-comparison]]) and the
representations of the native compiler (`docs/native/compiler-design.md` §6).

## Worth reading first

Cohen, Crance and Mahboubi, *Trocq* (`docs/papers/2310.14022.pdf`): a scale of
relation strengths, so that each transfer asks only for what it uses.
`docs/showcase/setoids.md` has the reasons for the choices made so far.

The text before the move to K1: `git show legacy-final-2026-12:issues/relational-transfer-core.md`.

## From merged issues

- [[dependent-relational-transport]]: A first dependent example must have really different indices: a constant family or an index changed only by `=` proves nothing. Say whether the moved value depends on which proof of `x ≈ y` was used, and ask for independence only where a client needs it.
- [[subtype-transfer-and-evidence]]: For subtypes, compare three ways to keep the proof in the value: an ordinary field with a relation that ignores it, a hidden (squashed) field, and reuse of a proof already at hand. A function that reads the proof can't respect the first relation, and can't be written for the second. A missing condition on the caller must be asked for in the statement, never added silently.
