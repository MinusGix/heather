---
title: A misspelled constructor in the last arm matches everything
status: open
labels: [language, patterns, diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
inductive Colour { Red, Green, Blue }
fn f(c: Colour) → Nat { match c { Red => 1, Gren => 2 } }
```

This checks. `Gren` isn't a constructor, so it is a variable, and it stands for `Green` and for `Blue`. Whoever wrote it believes
that `match` looks at every case, and that a missing one is an error.

In any other arm the mistake is found, because the arms after it can't be reached. With arguments it is found too, as
``Gren` isn't a constructor of `Colour``.

## Proposal

A variable in the last arm of a `match` that the arm doesn't use is an error or a warning if the type has constructors: write `_`. A
name that starts with a capital letter could be refused always, with the constructors listed. `lib/` writes `_ =>` or uses the name
nearly everywhere, so first count how many arms would have to change.

## Done when

The program above says that `Colour` has no constructor `Gren`, and `match c { Red => 1, other => g(other) }` still checks.
