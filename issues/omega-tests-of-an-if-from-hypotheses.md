---
title: `omega` takes a branch of an `if` when a hypothesis decides the test
status: open
labels: [omega,proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num; import std::core::bool; import std::core::condition;
theorem p(n: Nat, h: ¬(n = 0)): (if n = 0 { 1 } else { 2 }) = 2 { by omega }
```

    omega: counterexample to (if n == 0 { 1 } else { 2 }) == 2 [if n == 0 { 1 } else { 2 } = 3, n = 1]

`rw(Condition::skipped(h)); Refl()` works. Every loop with a test has this step, and the counterexample is confusing, since no such number is possible.

## Done when

`p` checks. `omega` could split on the test of each `if` between numbers, as it does for `min`.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].
