---
title: "A match should change the hypotheses too, without `generalizing`"
status: closed
thread: Generalize h with its passed hypotheses
labels: [elaborator, matching, proofs, lost-in-cutover]
area: language
milestone: [none]
created: 2026-11-17
updated: 2026-12-24
---

Splitting on a value should change what is known about it. In

```heather
theorem pred_lt(n: Nat, h: 0 < n): n - 1 < n {
    match n { Zero => by omega, Succ(k) => by omega }
}
```

the first arm still has `h: 0 < n`, so `omega` can't see that it is impossible:

    omega: counterexample to … < 0 [n = 1]

It works after `match n generalizing (h) { … }`. That word is a tax: the standard library writes `generalizing` more than 800 times, and a reader has to learn it before the first proof about a list. The old checker did this without being asked.

The [cut list](../docs/kernel/k1-language-cut-list.md) of December 20 wanted to drop the word `generalizing`, since the old library had no use of it. The new library needs it, because the arms no longer do this by themselves.

## What should happen

An arm sees every hypothesis that mentions the value with the value replaced, as the goal already is. The word stays for naming more, or goes.

What makes it hard, from the old work:

- A hypothesis that the arm hands on together with the equation of the arm (`trans(e, h)`) is wanted as it was written. The old rule for this was about how the call looks, and it surprised people: `subst(compiled, linked)` left `compiled` unchanged, and the error came in another arm. The rule should be one that a reader can predict without knowing the elaborator.
- Changing every hypothesis costs time where nobody needs it. It could wait until an arm uses one.

Where to start: `crates/elab-v2-arena/src/nominal.rs` already does this for the facts of an `if` or a loop, not for a parameter `h: P(x)`.

## Done when

`pred_lt` checks as written, the library's uses of `generalizing` are gone or few, and [[match-arm-equation-k1]] uses the same rule for its equation.

The text before the move to K1: `git show legacy-final-2026-12:issues/match-eqbind-generalizes-passed-hypotheses.md`.

## Log

- 2026-12-24: **Done.** An arm changes every fact that mentions the value, and every fact about such a fact. There is no exception to learn, and it doesn't depend on how the arm uses them. `pred_lt` checks as written.
  - The worry above, `trans(e, h)`: with `match e: f(n)` and `h: f(n) = y`, the arm has `e: f(n) = C` and `h: C = y`, so `trans(e, h)` still says `f(n) = y`.
  - Facts that no arm uses are left out of the term again. Otherwise a function would depend on proofs that it doesn't need.
  - `generalizing (h)` for such a fact does nothing any more. [The spelling pass](../docs/library/spelling-pass.md) takes it out of the library. It keeps its meaning for a value that doesn't mention the scrutinee, for a hypothesis named with `with (ih)`.
  - It costs no time that can be measured: `std` and `k1` take 22 to 24 s on one core before and after, `x86` 90 s before and 84 s after.
- 2026-12-24: One exception, for something that has no name: the hidden result of the recursion. In `match more: f(rest) { Some(n) => proof(rest, n, more), … }` the call passes `more`, which is about `f(rest)`, and the result of the recursion was already about the case. The kernel refused that with no word about why. Now that result stays as it was, and a result that is named with `with (ih)` changes like every other fact. The test is `sum_all_proves` in `crates/k1-cli/tests/recursion.hthr`.
