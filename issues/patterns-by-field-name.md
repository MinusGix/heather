---
title: Match a record by its field names (filed twice)
status: open
labels: [patterns, elaborator, syntax, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Filed by mistake: [[named-and-partial-patterns]], from the same day, covers it. To be closed as merged into that one.

One example to carry over: `match xs { Cons(tail := t, ..) => t, Nil => 0 }` on a `List<Nat>` checks, and `t` is the head. The old tests are in `git show legacy-final-2026-12:lib/_tests/lang/record_pattern_tests.hthr`.
