---
title: A missing match arm is named
status: open
labels: [frontend, diagnostics, elaboration, lost-in-cutover]
area: language
created: 2026-08-16
updated: 2026-12-24
milestone: [none]
---

```heather
fn a(b: Bool) → Nat { match b { true => 1 } }
fn b(o: Option<Nat>) → Nat { match o { Som(x) => x, None => 0 } }
fn c<A>(d: A, r: Res<Res<A>>) → A { match r { Stuck => d, OutOfFuel => d, Out(Out(v)) => v } }
```

All three give the same two words, under the whole `match`:

```
error: missing arm
```

The old checker said which: `` `match` is missing an arm for `Stuck`, `OutOfFuel` ``. Of a type with
twenty constructors, or a match on several values, that is the part one needs.

- Name the missing constructors, as a pattern that can be pasted: `false => _`, `Out(Stuck) => _`.
- For a misspelled constructor such as `Som(x)`, say that `Option<Nat>` has no constructor `Som`.
- Put the mark on the word `match`, not on all lines of it. For a nested pattern, the message
  says which part is missing, and the place stays the outer `match`, since that is where the new arm goes.
- `duplicate arm or unreachable pattern` should mark the arm that is never reached.

`crates/elab-v2-arena/src` says `missing arm` where it has the list of constructors at hand.

## Done when

The three functions above name `false`, `Som`, and `Out(Stuck)` with `Out(OutOfFuel)`.

The text before the move to K1: `git show legacy-final-2026-12:issues/inner-column-diagnostic-span.md`.
