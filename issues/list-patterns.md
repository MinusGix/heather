---
title: "`[]` and `[x, ..t]` as patterns"
status: open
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
