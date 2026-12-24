---
title: "An instance for each value isn't found if what it tells is a `λ` with unknowns inside"
status: open
labels: [elaboration,classes]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A need such as `inst q: ∀ a: A, Small(next(a), g, e)` is searched for a variable `a`, and `g` may not depend on it. If an instance says what `g` is as a call, that works, and as a `λ` it doesn't:

```heather
inst fn bind(…) → Small(p.bind(next), either_of(f, only_if(d, g)), d && e)          // found, also inside of itself
inst fn bind(…) → Small(p.bind(next), λ x => f(x) || (d && g(x)), d && e)           // only once, and not inside of itself
```

`prune` in `crates/elab-v2-arena/src/solve.rs` replaces an unknown that sees `a` by one that doesn't. It goes through calls, and not under a `λ`, where the variables have other numbers. That is my reading. I didn't try to change it.

[parse_reader.hthr](../examples/compiler-sketch/parse_reader.hthr) uses the first form.

## Done when

Both forms are found.
