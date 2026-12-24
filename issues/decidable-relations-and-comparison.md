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
- `DecidableRel<A>(R)` in `lib/std/core/relation/props.hthr`, with instances
  for `≤` on `Nat` and `Int` in `lib/std/order/order.hthr`;
- `Cmp<A>` in `lib/std/algebra/algebra.hthr`, an order together with its test,
  used by `max_of`.

So a list of numbers can't be compared with `==` in a program, although
`DecEq`-like evidence exists for it under another name:

```heather
import std::data;
fn low(xs: List<Nat>) → Bool { [1, 2] == xs }
```

```
error: this proposition has no `Decide` instance, so it can't be tested: [1, 2] == xs
```

## What is needed

- One class for deciding equality, and lists, pairs and options as instances
  that `==` finds.
- Say what `DecidableRel(R)` adds over `Decide<R(x, y)>` for all `x`, `y`, and
  keep one of them.
- Keep the laws apart: a linear order may have no test. `min`, `max` and
  sorting ask for the test in addition.
- A comparison that gives back which of the three cases holds
  ([[trichotomy-proposition]]). `Cmp` then goes, or becomes that.

## Done when

The example above works, and `DataDecEq` and `Cmp` are gone or have a written
reason to stay.

The text before the move to K1: `git show legacy-final-2026-12:issues/decidable-relations-and-comparison.md`.

## Log

- 2026-12-24: 2026-12-24: What `DecidableRel(R)` adds over `Decide<R(x, y)>` for all `x` and `y`: it can be looked for. A parameter `inst test: ∀ x, y: K, Decide<same(x, y)>` is accepted, and a call that needs it says "expected instance class". With `inst test: DecidableRel<K>(same)` the instance is found. The comparison of two matrices needs a test for the entries, so it uses `DecidableRel`, and `ℕ`, `Int`, `Mod(n)` and `Rat` each have an instance for their own `≈`. Each only repeats its `Decide`. If instance search could go below a `∀`, these four could go.
