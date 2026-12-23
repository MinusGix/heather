---
title: Write Thing::mk or Thing { … }, not MkThing
status: closed
labels: [stdlib,names]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

`lib/` has about 740 constructors named `MkThing`, used about 4,000 times beside
`MkPair`, `MkAnd` and `MkExists`. `Thing { field: x }` and `Thing::mk(x)` both
work today.

- [x] Drop the declared constructor name where it is only `Mk` and the type.
- [x] `MkPair`, `MkAnd` and `MkExists` follow
  [[k1-anonymous-constructor-literals]].

`lib/std/core` still has five files with `And::mk(…)` ([[self-hosted-front-end-brackets]]).

## Log

- 2026-12-23: Done. A struct's constructor is only `Thing::mk`, and the compiler no
  longer makes up `MkThing`. The library's 9,300 uses are rewritten: pairs are
  `(a, b)`, proofs of `∧`, `↔` and `∃` are `⟨p, q⟩` where the expected type is
  known, and the rest is `Thing::mk(…)`. An unknown `MkThing` says what to write.
  `scripts/drop-mk` does the same for a branch, and `scripts/rattle-import` writes
  the new forms. Where fields would read better than `mk`, change it when you touch
  the file.
