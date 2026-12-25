---
title: One way to say that a relation can be tested
status: open
labels: [stdlib,mathematics,order,decidability,design]
area: mathematics
created: 2026-09-02
updated: 2026-12-24
---

"Can this relation be tested?" and "which laws does it satisfy?" are two
questions. The library answers the first in several ways that don't know each
other:

- `Decide<P>` and `DecEq<A>` in `lib/std/core/bool.hthr`;
- `DataDecEq<A>` in `lib/std/core/fintype.hthr`, a second class for the same
  thing as `DecEq`, used by the data structures;
- `DecidableRel<A>(R)`, with instances for `≤` on `Nat` and `Int` (gone since 2026-12-24, it is `Decidable(R)`);
- `Cmp<A>` in `lib/std/algebra/algebra.hthr`, an order together with its test,
  used by `max_of`.

Since 2026-12-24 `DecEq` is the class for equality: `==`, `if a = b` and `by decide` ask for it, lists, options, pairs and results have an instance,
and `generate decidable_eq(T);` makes one for a type of one's own. What is left is the other three.

## What is needed

- `DataDecEq` goes: the data structures ask for `DecEq`. `compares` in `lib/std/data/list/equal.hthr` leads from one to the other today.
- Whether `DecEq<A>` should be `Decidable<A>(=)`. It has the answer as a `Bool` of its own, which `==` and the compiler use.
- Keep the laws apart: a linear order may have no test. `min`, `max` and
  sorting ask for the test in addition.
- A comparison that gives back which of the three cases holds
  ([[trichotomy-proposition]]). `Cmp` then goes, or becomes that.

## Done when

`DataDecEq` and `Cmp` are gone or have a written
reason to stay.

The text before the move to K1: `git show legacy-final-2026-12:issues/decidable-relations-and-comparison.md`.

## Log

- 2026-12-24: What `DecidableRel(R)` adds over `Decide<R(x, y)>` for all `x` and `y`: it can be looked for. A parameter `inst test: ∀ x, y: K, Decide<same(x, y)>` is accepted, and a call that needs it says "expected instance class". With `inst test: DecidableRel<K>(same)` the instance is found. The comparison of two matrices needs a test for the entries, so it uses `DecidableRel`, and `ℕ`, `Int`, `Mod(n)` and `Rat` each have an instance for their own `≈`. Each only repeats its `Decide`. If instance search could go below a `∀`, these four could go.
- 2026-12-24: Done (question 428): `fn Decidable<A>(R: A → A → Sort) → Sort { ∀ x, y: A, Decide<R(x, y)> }` in `lib/std/core/bool.hthr`. Instance search goes below a `∀`, and uses such a parameter for `R(x, y)`. So it is a name and no class, a type never declares it, and `DecidableRel`, `DecideLe` and eleven instances that repeated a `Decide` are gone. The two fields of `Compare` are `Decidable<A>(<=)` and `Decidable<A>(=)`. Two of the eleven were for words of any size, whose order unfolds to `<=` on `ℕ`, which has a test already.
