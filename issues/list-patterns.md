---
title: "`[]` and `[x, ..t]` as patterns"
status: closed
labels: [syntax,match]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`[x, ..t]` builds a list, and it can't take one apart:

    import std::core;
    fn first(xs: List<Nat>) → Nat { match xs { [] => 0, [x, ..t] => x } }

The message is ``this pattern takes a type with one constructor apart, and `List<Nat>` isn't one``. So every function on
lists matches on `Cons(x, t)` and builds `[x, ..t]`, two spellings for one thing in one line:

    Cons(y, t) with (ih) => if x <= y { [x, y, ..t] } else { [y, ..ih] }

## Done when

`first` checks, and goals show list patterns this way.

## What was done

The parser reads `[]`, `[x, y]` and `[x, ..rest]` as the constructors, so everything that works for `Cons` works for them: patterns inside patterns, `with (ih)` and recursion on `rest`. Goals show `[x, ..rest]` and `[]` too, in terms
and in the arms of a `match`. Only an empty list whose type nothing else tells is still `Nil<Nat>`. The library itself is changed folder by folder, with `scripts/respell`.

`[n, ..x] == z` is an equation of the type that `x` tells, like `Cons(n, x) == z`. For a day it had the type that `z` was written with, such as `Path` for a `List<Nat>`, because `[1, 2]` can also be a set. A list with all its items,
`[1, 2] == z`, still takes its type from `z`, and `Cons(1, Cons(2, Nil)) == z` does not. So a script that writes brackets for `Cons` can change how such a statement is spelled, and `scripts/same-terms` shows where.
