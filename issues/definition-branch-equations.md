---
title: Use one branch of a function in a proof without writing it out
status: closed
labels: [proofs, elaboration, native, lost-in-cutover]
area: language
milestone: [lang-proof-modularity]
created: 2026-11-14
updated: 2026-12-24
---

Every proof about a function with an `if` starts by choosing a branch. The old checker made one theorem for each: `f::True` and `f::False`, `f::False::True` for an `if` inside an `else`, `f::Cons` for a `match`, and `f::induct` for a proof that follows the function's recursion. They had the condition as a hypothesis:

```heather
fn mx(a, b: Nat) → Nat { if a <= b { b } else { a } }
theorem use1(a, b: Nat, h: a <= b): mx(a, b) + 1 = b + 1 { rw(mx::True(a, b, h)); Refl() }
```

    unknown name `mx::True`

Today one states the equation and names the branch by its test:

```heather
have e: mx(a, b) = b := Condition::taken(h); rw(e); Refl()
```

That works, and it is short for a small function. Where it hurts: the right side has to be written out in full each time, so a proof about a function with ten lines in a branch repeats those lines. `rw(Condition::taken(h))` without the statement finds nothing if the `if` is still inside `mx`. A `_` for the right side isn't filled in. For a function with `decreases` there are two steps, `f_eq` and then the branch: `chain(f_eq(n), Condition::taken(h))`.

## What should happen

Either the theorems come back, made when they are first named, or `rw(mx, h)` unfolds `mx` and takes the branch that `h` decides, so that nobody has to name one. The second needs no new names. `by ground` proves `mx(a, b) + 1 = b + 1` already. It doesn't for a function with `decreases`, and it can't be used to rewrite.

The old rules worth keeping: a test on `P` is stated with `P` and `¬P`, not with `= true`; at most sixteen branches; what a `let` above the `if` says goes into the statement. 14 files of the old library used them.

`induct f(x)`, planned with the work on verified programs, replaces `f::induct`.

## Done when

`use1` can be proved without writing the branch's result, and a function with `decreases` needs one step, not two.

The text before the move to K1: `git show legacy-final-2026-12:issues/definition-branch-equations.md`.

## Log

- 2026-12-24: From `lib/std/cost/merge_sort.hthr`. After `rw(merge_eq(Cons(x, more), Cons(y, rest)))` the goal still says `match Cons(x, more) { Nil => …, Cons(head, tail) => match Cons(y, rest) { … } }`, so a reader sees the whole body and not the `if` that is left. `Condition::taken(h)` works on it. For a function with `decreases`, `by ground(log)` and `by ground(log_eq)` don't prove `n < 2 ⊢ log(n) = 0`, and `by grind(log_eq)` says "constant pattern binding every parameter". A branch that uses its test fits neither `Condition::taken` nor a lemma: [[lemma-about-an-if-that-uses-its-test]].
- 2026-12-24: Ten theorems in `lib/std/number` do nothing else than take one branch: `gcd_step`, `bezout_step`, `prime_factors_none`, `prime_factors_step`,
  `factor_from_stop`, `factor_from_found`, `factor_from_next`, `sieve_from_nil`, `sieve_from_stop` and `sieve_from_next`. The longest is
  `chain(factor_from_eq(n, d), chain(Condition::skipped(large), Condition::taken(g)))`. If `omega` decided the tests from what is in scope, no `h` would have to be named, and
  `omega` itself could prove `f(n) = 2` from `¬(n = 0)` for `fn f(n: ℕ) → ℕ { if n = 0 { 1 } else { 2 } }`. Today it answers with `f(n) = 3`.
- 2026-12-24: `rw(f)` puts what `f` does in the place of its calls, and `rw(mx, Condition::taken(h)); Refl()` proves `use1`. Calls inside a recursive function stay calls. One with `decreases` changes by its `f_eq`, so `rw(f, Condition::skipped(h))` is enough. `larger_is`, `twice_steps`, `down_steps` and others in crates/k1-cli/tests/goals.hthr test it. The theorems `f::True` do not come back.
