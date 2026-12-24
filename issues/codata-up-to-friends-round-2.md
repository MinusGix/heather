---
title: Write infinite values with constructors and self-calls, not as a state machine by hand
status: open
labels: [codata, coinduction, elaborator, lost-in-cutover]
area: interaction-trees
created: 2026-11-02
updated: 2026-12-24
milestone: [none]
---

Infinite values can only be written as a state machine by hand. In the previous toolchain one wrote the constructor and the call, as in Agda or Rocq:

```heather
codata Stream<A> { Cons(head: A, tail: Stream<A>) }
fn nats(n: Nat) → Stream<Nat> { Cons(n, nats(n + 1)) }
// today: unknown name `nats`, and `codata` means `inductive` ([[codata-means-inductive]])
```

What works today is a `coinductive` type with `corec`, which gives a state and one step for each observation:

```heather
coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
fn nats(n: Nat) → Stream(Nat) { corec Stream n { head => |n: Nat| n, tail => |n: Nat| n + 1 } }
```

For a type with one shape, such as `Stream`, the rest is the elaborator's work. A type with several shapes also needs something from the kernel, or an encoding: [[coinductive-tree-types]].

## What the old one could do and today's can't

- A function with a self-call under a constructor, also when it is several constructors deep.
- `match` on data in such a function, also when the type has indices.
- Types with several constructors. `coinductive Delay(A: Sort) { step: Or<A, Delay(A)> }` gives "unknown name `Delay`", and a field that is a function into the type (`next: Nat → Loop(S)`) gives "expected type". A field's type can't name an earlier field either.
- Self-calls under a function that keeps structure ("friends"): `add(nats(n), nats(n))`, `bind(t, h)`, or `trans(r1, r2)` in a proof. Without this, a proof that two runs agree has to guess a relation that its own steps land in.

The library works around it. A `CoTree` (`lib/std/codata/coitree/core.hthr`) packs a type of states with a clock, so it lives one universe higher than its results. `Bisim` is agreement at every depth, and `Eutt` is agreement of traces in both directions. Neither is a coinductive relation.
So a `CoTree` or a `Partial` value can't be an element of a `List` or an `Option`, and an answer in an event can't be one
either. 34 old files used `CoTree`, which was an ordinary `Type` then.

## Facts to keep

- The old design is `docs/inductives/codata-elaborator-design.md` (§5.4 to §5.6). The carrier for friends is a well-founded tree over seeds, existing trees and calls of friends, with a predicate that every node sits at the index that its parent wrote.
- Left open there: a friend at the top of a body, friends that call other friends, class arguments of friends (wanted for power series over a ring), and a child at another instance of the family (wanted by a direct recursive `bind`).
- Where a self-call sat under `trans`, the old library often did without friends: it stated the hypothesis for the relation that the step lands in (`docs/itrees/coitree-design.md` §7.9).
- `Eutt::trans` must not be allowed around a self-call. With it, `spin ≈ CTau(CRet(0))` would prove itself, and that is false. Transitivity with `Bisim` on either side and the congruence of `bind` are fine.

## Done when

The first example checks, `match` works in such a function at an index, and one agreement proof uses its hypothesis under `bind`. [[eutt-tactics]] builds on that.

The text before the move to K1: `git show legacy-final-2026-12:issues/codata-up-to-friends-round-2.md`.

## From merged issues

- [[corec-match-on-index-term-inline-sig]]: A match on a term that the result's index mentions has to refine the index of the value that is built. The old elaborator could do it only for a type with a name for its shape. With `c(n): CountA<Type>(n)` and arms `Zero => TickA(Nat, 0, …, c(1))` it said that `TickA` is a constructor of another type. Test this at a literal and at an unknown index.
