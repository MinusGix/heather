---
title: omega shows a false counterexample when it runs out of cases
status: open
labels: [tactics, diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`omega` takes every `∨` apart in turn, which makes 2ⁿ cases for n of them, and gives up at a limit. Then it
shows the numbers of its last attempt as a counterexample, though that attempt didn't use the `∨`s that were left:

```
theorem hyps9(a, …, i: Nat, ha: a == 0 ∨ a == 2, …, hi: i == 0 ∨ i == 2): a + … + i != 17 { by omega }

error: omega: counterexample to a + b + c + d + e + f + g + h + i != 17 [i = 0, …, b = 0, a = 17]
```

`a = 17` breaks `ha`, and the claim is true. There are two such places, and both can be reached without anything
new in the library:

- **Hypotheses**, from nine of them (`omega_in` in `crates/elab-v2-arena/src/tactics.rs`).
- **Facts from `register omega`**, from six of them (`settle` in `crates/elab-v2-arena/src/tactics/facts.rs`).

It also takes apart what has nothing to do with the goal. With twelve such hypotheses, `f != 1` takes
100,000 kernel steps, though it needs one of them.

## The way out

A failed attempt has numbers for all unknowns. Every `∨` can be tested on them. If one is false, its
cases are next. If all are true, the numbers are a real counterexample, and there is nothing left to do. At the limit,
say that it gave up.
