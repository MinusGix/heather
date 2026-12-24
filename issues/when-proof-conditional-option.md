---
title: "When: a value that is there exactly when P holds"
status: open
labels: [language, elaborator, library, lost-in-cutover]
area: language
created: 2026-11-14
updated: 2026-12-24
milestone: [none]
---

`When<T, P>` is a value that is there exactly when `P` holds: `Present(value, proof)` or `Absent(no proof)`. It is
what a lookup should return. An `Option` says "nothing found". A `When` also says why that is right.

The type and its functions are in `lib/std/core/when.hthr`: `val`, `map`, `and_then`, `of`. The design is
`docs/language/when-design.md`. The old checker had four conveniences around it that K1 doesn't have:

1. **The tested call.** Where a `When<T, P>` is wanted, a call that needs a proof of `P` may leave it out. It is
   tested, as `f?(x)` is for an `Option` ([[guarded-to-option-adapter]]). No word marks it: Minus turned down `checked` on 2026-11-14.
2. **`if let Present(v, h) = w { … } else { … }`** gives `¬P` in the `else`.
3. **`?`** on a `When` in a function that returns one ([[question-mark-leaves-early]]).
4. **A `When<T, P>` as a `T`** where `P` is known from the scope.

Before building any of it, look at who uses `When` in `lib/std`. If nobody does, 1 and 2 first, with one real
caller.

## Questions for later

Is `When` the right name, and is the `else` in 2 only for `When` or for every type?

## Done when

A lookup in a map of the library returns a `When`, and a caller uses it without naming a constructor.

The text before the move to K1: `git show legacy-final-2026-12:issues/when-proof-conditional-option.md`.
