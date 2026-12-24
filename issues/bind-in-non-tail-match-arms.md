---
title: An action inside a branch whose value goes into a variable
status: open
labels: [frontend,elaboration,ergonomics]
area: language
milestone: [lang-sequencing]
created: 2026-11-01
updated: 2026-12-24
---

In a program with actions, an action can stand in the middle of an expression: `(<- next) + 1`. It can't in a branch whose value goes into a variable:

```heather
fn Option::bind<A, B>(o: Option<A>, k: A → Option<B>) → Option<B> { match o { None => None, Some(a) => k(a) } }
fn g(o: Option<Nat>, b: Bool) → Option<Nat> { let r := if b { (<- o) + 1 } else { 0 }; Some(r) }
```

    type mismatch
    expected: Option::<?1>
       found: Nat

What works is to make the whole `if` an action:

```heather
let r <- if b { Some((<- o) + 1) } else { Some(0) };
```

A branch that changes a variable after an action is refused too: with `let mut a := 0;`, `if b { let y <- o; a := y; }` says "assignment requires a local var in this block".

## What should happen

Both forms check. The rest of the block becomes a function of the values that the branches give, and each branch ends by calling it. So the rest is there once, however many branches there are. Statement `if`s in a row need the same thing ([[statement-ifs-in-a-row-run-out-of-fuel]]), and so do early exits ([[pure-imperative-statements]]) and `x?` in a branch.

In the old checker this wasn't built either. There, `return` in such a branch copied the rest of the block into every branch, and the time doubled with each one.

An open point from there: if a `match` has a written result type, that type is about the value of the branches, not about the action. The rewritten `match` has to use it that way.

## Done when

`g` checks, a changed variable after an action checks, and 40 such branches in a row take time in step with their number.

The text before the move to K1: `git show legacy-final-2026-12:issues/bind-in-non-tail-match-arms.md`.
