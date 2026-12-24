---
title: "induct f(x): one goal for each way through a function"
status: open
thread: Make compiler correctness proofs elegant
labels: [tactics, proofs, induction, native, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-11-16
updated: 2026-12-24
---

A proof about a recursive function usually repeats the function's own tests. `induct f(x)` gave one goal for each way
through the body, with the tests as facts and a hypothesis for each recursive call. The old library had 80 of them. Today:

    error: expected `match f(x) { … }`, since there is no induction along a function yet and only a variable can follow `induct`

It comes back with the design for verified programs (`docs/language/working-on-goals-design.md`, section 5 and Decided).
This issue says what it has to do then.

- **A `match` on a call's result is a test.** In the function `emits` of [[cases-on-hypothesis-tactic]] the case `Seq` has two ways: the
  first call gives `None`, or it gives `Some(c)` and the second call runs. The goals are `Seq::None` and `Seq::Some`, not one `Seq`.
- **A hypothesis for each recursive call**, also for `emits(b, c.code, c.names)`, which only makes sense inside `Some(c)`.
- The same through `and_then`, `map`, `e?` and a test that stops early.
- Cases that contradict a fact in scope close by themselves. Then a theorem has an arm only where there is something to say.
- For a function with `decreases`, and for a loop: one goal for a step, one for the end.
- Fixed and changing parameters are told apart, so that a hypothesis is general enough (`p` and `n` above change).

The function's equations, one for each way through the body (`f::True`, `f::Seq::Some`), were generated beside it. Now there is one,
`f_eq`. [[definition-branch-equations]] has that.

## Example goals

1. `emits(s, p, n) = Some(c) → p <= c.code`
2. `binary_search` finds an index only if the value is there.
3. `gcd(a, b)` divides `a` and `b`, with `decreases`.
4. A loop's invariant holds after each step.

A rough count in `lib/std`: 157 recursive functions test something that they compute, and 82 theorems seem to repeat such a test.
Old design: `docs/tactics/functional-induction-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/induct-through-result-matches.md`.

## From the audit of 2026-12-24

- The audit counts `induct f(…)` 80 times in 26 files, and `f::induct` by name 9 times. Old code: `crates/elab/src/function_induction.rs`. The equations of each branch are [[definition-branch-equations]].
