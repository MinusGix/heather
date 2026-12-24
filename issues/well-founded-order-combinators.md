---
title: Recursion on a pair or another well-founded order
status: closed
labels: [stdlib, mathematics, order, termination, lost-in-cutover]
area: mathematics
milestone: [math-order-fixpoints]
created: 2026-11-10
updated: 2026-12-24
---

Some functions get smaller in a way that no single number shows. Today
`decreases` takes one `Nat`:

```heather
fn ack(m, n: Nat) → Nat decreases (m, n) { … }
```

```
error: decreases measure must have type Nat: type mismatch
```

The old checker accepted a tuple of numbers here, compared from left to right,
and also guessed simple measures by itself ([[measures-found-again]]). Four files of the old library used a tuple. Work lists, rewriting systems and
algorithms on graphs often need such an order, or one on multisets.

The library has the theory. `lib/std/core/relation/transition.hthr` defines
`Acc` and `WellFounded` with `Acc::lex`, `WellFounded::lex`,
`WellFounded::plus`, `WellFounded::star_compose` and `WellFounded::nat_pred`.
It sits inside the file about simulation diagrams, and `decreases` can't use it.

## What is needed

- `decreases (a, b)` for numbers compared from left to right.
- `Acc`, `WellFounded` and their recursion principle in a file of their own.
- The order given by a measure into an ordered type, the order on a sum, and
  the multiset order of Dershowitz and Manna (over the bags of
  [[finite-maps-and-multisets]]), each proved well-founded once.
- A way for `decreases` to take such an order.

## Done when

`ack` above is accepted, and one function on a work list cites a library order.

Old parts to reuse: `git show legacy-final-2026-12:issues/lexicographic-measures.md`
and `issues/measure-inference.md` describe how the tuple and the search were done.

The text before the move to K1: `git show legacy-final-2026-12:issues/well-founded-order-combinators.md`.

## Closed on 2026-12-24

`ack` is accepted, also without `decreases`: the search tries two numbers compared from left to right after the single
numbers and sums. `lib/std/core/relation/descent.hthr` has `Acc`, `WellFounded` and the class `Descent`, whose instances
are the orders that `decreases` takes. Each of these is proved well-founded once:

- pairs from left to right (`WellFounded::lex`), and one type after another (`WellFounded::in_turn`, for `Or<A, B>`);
- the order through a function into an ordered type (`WellFounded::via`);
- the order of Dershowitz and Manna, as single steps: one entry is replaced by any number of smaller ones, and the
  places in the list don't count (`Work` in `lib/std/data/list/work.hthr`). `Acc::plus` in `transition.hthr` gives any
  number of such steps.

`crates/k1-cli/tests/descent.hthr` has a program for each of them, two of them on work lists. `transition.hthr` had an
`Acc` and a `Lex` of its own, and now uses these.

What it doesn't do: the rank that lets functions call each other without getting smaller is only there for a measure
that is a number. With pairs, write the rank as a part: `decreases (n, 1)` and `decreases (n, 0)`.
