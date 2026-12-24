---
title: `sized([1, 2]) = sized([2, 4])` is refused: the second list is guessed from the length of the first
status: open
labels: [elaboration,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num;
import std::data::list::list;

inductive Sized<K>(n: ℕ) { mk(xs: List<K>) }

fn sized<K>(xs: List<K>) → Sized<K>(len(xs)) { Sized::mk(xs) }

theorem two: sized([1, 2]) = sized([2, 4]) { ?goal }
```

> error: type mismatch

and it points at the `2` of the second list, without saying what was expected. With numbers that say their type, `[(2: ℕ), 4]`, it works. It also works with the same list on both sides, and without `<K>`.

The second side has to be a `Sized<ℕ>(len([1, 2]))`. I think that `len(?xs)` and `len([1, 2])` are compared part by part before the second list is read, so `?xs` becomes `[1, 2]`,
and then `2` isn't `1`. But two lists of one length needn't be the same list. For a function that computes, such a guess has to wait until the argument is there.

Vectors and matrices met this as long as `Vector::of(xs)` had the type `Vector<K, len(xs)>`. Now one writes `[1, 2]`, and the type says the size ([[collection-literal-spread]]).

**Done when** the example prints its goal.
