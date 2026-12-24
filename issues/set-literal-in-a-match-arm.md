---
title: A literal `[]` for a set, in an arm of a `match`
status: open
labels: [frontend,notation,collections]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`[1, 2]` is a set where a set is expected ([[finite-set-notation]]). In an arm of a `match`, that only works if the elements say their type themselves:

```heather
import std::finite;

fn small(n: ℕ) → FinSet<ℕ> { match n { 0 => [], _ + 1 => [1] } }
```

```
error: type mismatch
expected: FinSet<Nat>
   found: List::<?5>
```

`[1]` in the second arm is fine, and `[]` is as well outside of a `match`, also in the branches of an `if`. `[Nil]` for a set of lists fails like `[]`.

Two more places where a set or multiset is expected, and the literal stays a list:

```heather
fn maybe → Option<FinSet<ℕ>> { Some([1]) }                                              // found: Option::<List::<?6>>

theorem more(m: Multiset<ℕ>): Multiset::of([1]) + m = [1] + m { Refl() }                // expected: List<Nat>, found: Multiset<Nat>
```

`m + [1]` works, and so does `[1] ∪ s`. For `+`, the operand on the left decides. ([[list-literal-left-of-append]] is similar.)

## What it costs

- `FinSet::of([])` in `FinSet::below` and `FinSet::of([Nil])` in `FinSet::lists`, the first arms of two functions in `lib/std/finite`.
- `Multiset::single(x) + m` in the heaps (`lib/std/data/heap`, `lib/std/finite/examples.hthr`), about 25 times, where `[x] + m` would say it.

## Done when

The four examples check, and these places are written that way.

## Log

- 2026-12-24: The four examples check, for any type with an instance of `Operator::FromList`. In an arm, the instance inside of `FinSet<ℕ>` wasn't found yet, and the solver could fill a hole twice. A literal now waits for its type like a number does, so `Some([1])` works, and in `[1] + m` the other operand decides. Tests: `crates/k1-cli/tests/sets.hthr`. Left: the places in `lib/`.
