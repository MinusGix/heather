---
title: "`self` on a later parameter is ignored, and `x.f(a)` calls something else"
status: open
labels: [elaborator, bug, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

With `x.f(a)`, `x` is always the first argument of `f`. The old checker let a function say which one it is, by the word `self`:

```heather
struct Tm { size: Nat }
fn Tm::step(env: List<Nat>, self t: Tm) → Nat { t.size + len(env) }
fn u(t: Tm) → Nat { t.step([1]) }
```

    type mismatch

The word `self` is read and then ignored, so `t` goes to `env`. If both parameters have the same type, there is no message, and the call means something else:

```heather
fn Tm::minus(a: Tm, self t: Tm) → Nat { a.size - t.size }
theorem u(): (Tm::mk(5)).minus(Tm::mk(3)) = 2 { Refl() }      // checks; it was 0 in the old checker
```

It matters when the type of the receiver needs an earlier parameter: `Cursor::advance(source: List<T>, self c: Cursor(source))`. About 30 files of the old library had such a function. If the earlier parameter can be found from the receiver, it can be `{implicit}`, and then the call works today. That covers `Cursor`. An environment or a context that comes first by habit can go second.

## What should happen

Either the receiver goes to the parameter marked `self`, wherever it stands, or `self` on another parameter than the first explicit one is an error that says to move it. I propose the error now, and the full form only if porting the old library's functions shows a real need.

Start in `crates/elab-v2-arena/src/surface.rs`, where a method call is put in order. Calls on propositions are in [[method-calls-on-propositions]].

## Done when

`u` in the second example is 0 or refused.
