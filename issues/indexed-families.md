---
title: "Types indexed by values: recursion on them, and arms that cannot happen"
status: open
labels: [frontend, elaboration, inductives, design, lost-in-cutover]
area: language
milestone: [math-metatheory]
created: 2026-07-26
updated: 2026-12-24
---

A type indexed by a value, such as a vector by its length, can be declared today, and `match` on it leaves out the arms that can't happen, if the index is one natural number:

```heather
inductive Vec<A>: Nat → Sort { VNil: Vec(0), VCons(n: Nat, x: A, xs: Vec(n)): Vec(Succ(n)) }
fn first<A>(n: Nat, v: Vec<A>(Succ(n))) → A { match v { VCons(m, x, xs) => x } }
```

Checked on 2026-12-24. Two things that the old checker did are missing.

## 1. A function on such a type can't call itself

```heather
fn toL<A>({n: Nat}, v: Vec<A>(n)) → List<A> { match v { VNil => Nil, VCons(m, x, xs) => Cons(x, toL(xs)) } }
```

    unknown name `toL`

With `n` written as an ordinary parameter and `toL(m, xs)` the message is "fixed recursive parameter depends on accumulator". What works is `VCons(m, x, xs) with (ih) => Cons(x, ih)`. That is enough for an evaluator of typed expressions, but no help when another parameter changes on the way.

## 2. Impossible arms with other indices

If the index is a list, a tree or another type with recursion, or if there are two indices, every arm is demanded:

```heather
inductive Le: Nat → Nat → Sort { LZ(n: Nat): Le(0, n), LS(m, n: Nat, h: Le(m, n)): Le(Succ(m), Succ(n)) }
theorem down(m, n: Nat, h: Le(Succ(m), Succ(n))): Le(m, n) { match h { LS(a, b, k) => k } }
```

    missing arm

The same for `match m {}` on a proof that something is in the empty list. A relation between two states of a machine, or a typing judgment, has two or three such indices, so this blocks proofs about languages. One then writes the type of the result as a `match` on the index by hand.

What to do about it: a goal about `Le(Succ(m), Succ(n))` is proved for all indices `i`, `j` with `i = Succ(m)` and `j = Succ(n)`, and each arm uses its equations. An arm whose equations clash is empty, and one with `Succ(a) = Succ(m)` gets `a = m`. The equations are about the index types only, so this needs no new rule.

## Also wanted

- An index that is an implicit constructor argument, `C({t: T}, x: E(t)): E(t)`, says "unsupported constructor".

## Done when

`toL`, `down` and the empty-list proof check as written, and a relation of a small language with three indices is proved deterministic in `examples/`.

The text before the move to K1: `git show legacy-final-2026-12:issues/indexed-families.md`.

## From merged issues

- [[iwf-inversion-recursive-index]]: A test: the tail of a proof about all members of a list, by `match` at the index `Cons(x, xs)`. The old checker could not do this either for indices that are lists or trees, only for numbers and plain enumerations.
