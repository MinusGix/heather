---
title: `owned fn` and `runtime fn` are accepted and ignored
status: closed
labels: [elaborator,ownership,native]
created: 2026-12-22
updated: 2026-12-22
area: language
---

Both words parse and then do nothing. This checks, although it returns its list twice, which the
ownership rules existed to refuse:

    owned fn twice(xs: List<Nat>) → Pair<List<Nat>, List<Nat>> { MkPair(xs, xs) }

A reader has every reason to think that something was checked. Refuse both words, with a message
that says ownership is not checked yet, until part E of the
[compiler design](../docs/native/compiler-design.md) §16 gives `owned` its meaning. `runtime fn` does
not come back. Files under `lib` that still use either word need changing first.

## Log

- 2026-12-22: Fixed. Both words are refused at the word, with a message that ownership is not checked yet. No library file declared one, only comments mention them. The examples of the previous toolchain under `examples/` that use `owned fn` are not checked by any test and are as they were.
