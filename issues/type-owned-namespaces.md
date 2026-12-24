---
title: A name is found through the type that is expected
status: open
labels: [frontend, syntax, elaboration, design, modules, lost-in-cutover]
area: language
created: 2026-08-05
updated: 2026-12-24
milestone: [none]
---

Names belong to types: `Option::map`, `Tree::fold`. Where the checker knows the type, the short name should be enough.
With a value in hand it is: `o.map(f)`. With only a goal it isn't:

```heather
import std::core; import std::num;
struct Foo { x: Nat }
fn Foo::blorp(n: Nat) → Foo { Foo { x: n } }
fn f() → Foo { blorp(3) }
```

```
error: unknown name `blorp`
```

A `Foo` is expected, so `blorp` can only be `Foo::blorp`. Constructors are found this way today. The old checker found the
other members too, for one week before the move.

Rules that the old one had, and that are worth keeping:

- It is a last resort. A name that is in scope as usual keeps its meaning.
- If any other visible name is spelled the same, the goal doesn't choose. The error lists both. Lean tries every reading and keeps
  the one that checks, so a new lemma elsewhere can change what an old proof means. We don't do that.
- The type of the goal picks the *type* that owns the name, never which lemma fits.

Inside a function `T::f`, the other members of `T` are found by their short names. That comes with `namespace T { … }`.

That library functions should have such names at all is [[names-into-namespaces]]. For
statements, `h.neg` with `h: Deriv(…)` is [[method-calls-on-propositions]].

## Done when

`f` above checks, and a second `blorp` in scope makes it an error that names both.

The text before the move to K1: `git show legacy-final-2026-12:issues/type-owned-namespaces.md`.
