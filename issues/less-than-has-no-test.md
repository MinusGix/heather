---
title: `if a < b` fails on lists, Int and String, which have a Compare
status: closed
labels: [classes,library,elaborator]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`Compare` promises that one can find out, but `<` has no test of its own. It works for a type only if what `<` unfolds to there happens to have one:

```heather
import std::core;
import std::num;
import std::finite::orders;
fn pair(a, b: Pair<Nat, Nat>) → Nat { if a < b { 1 } else { 2 } }     // checks
fn list(a, b: List<Nat>) → Nat { if a < b { 1 } else { 2 } }
fn int(a, b: Int) → Nat { if a < b { 1 } else { 2 } }
```

    error: this proposition has no `Decide` instance, so it can't be tested: List::Lt(a, b)
    error: this proposition has no `Decide` instance, so it can't be tested: iLt(a, b)

`<=` fails in the same way on these types, and both do on `String`, with `std::data::map::route`. On numbers, words, pairs, `Bool` and `Char` they work.

`Compare::le_test` and `Compare::eq_test` in `lib/std/finite/compare.hthr` are the instances for `<=` and `=`. There is none for `<`, and the one for `<=` isn't found here. The condition is shown unfolded, as `List::Lt(b, a)`,
so the search may no longer see the `<=` that it could match.

Found on 2026-12-24 by trying every comparison on every type of the library that has an order, with and without the orders imported ([[instances-depend-on-import-order]]). Related: [[decidable-relations-and-comparison]].

## Done when

`if a < b` and `if a <= b` work for every type with a `Compare`, and in `<A: Compare>`.

## Log

- 2026-12-24: Done. `a < b` on lists is `List::Lt(a, b)`, and `Compare::lt_test` is about the `<` of any order. If no instance fits directly, the search for
  instances now looks for the order of the type of `a` and compares its `<` with `List::Lt`. `<=` is a negation there, and has a test of its own if the inside has none.
  So it works for one's own types too, and inside of `∧`, `∨` and `¬` (`crates/k1-cli/tests/less.hthr`). A relation that isn't the `<` of its type stays without a test.
