---
title: A function that calls itself must mean itself, wherever the call stands
status: open
labels: [elaboration, recursion, design, lost-in-cutover]
area: language
created: 2026-09-25
updated: 2026-12-24
---

A function that calls itself should mean what it says, wherever the call stands. Today the call is known only in the arms of a `match` on a parameter, if that `match` is the whole body.

## It can mean another function

Outside those places the name isn't bound to the function, so it is looked up like any other. `half` is in the library:

```heather
import std::core; import std::num; import std::data;
fn half(n: Nat) → Nat { if 1 < n { half(n - 2) } else { 0 } }
theorem wrong(): half(9) = 3 { Refl() }
```

This checks. The function as written always gives 0. The body calls the library's `half`, without a word about it. With a name that isn't in the library the message is

    unknown name `hhx`

which sends the reader looking for a typing error, not for `decreases`.

## What is refused though it is fine

```heather
fn u(n, x: Nat) → Nat { let y := x + 10; match n { Zero => y, Succ(k) => u(k, x) } }     // unknown name `u`
fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }                  // unknown name `sum`
fn halves(n: Nat) → Nat { match n { Zero => 0, Succ(k) => match k { Zero => 0, Succ(l) => halves(l) + 1 } } }   // expected Sigma
```

All three check with `decreases n`. The third checks also as `Succ(Succ(l)) => halves(l) + 1`. The old checker took `match` inside a `let` or a second `match` on a part.

## What should happen

- The function's own name always means the function, in every position. If the checker can't see why the recursion ends, it says that, and offers `decreases …`. It must never fall back to a function of the library.
- A recursion on a part of a parameter needs no `decreases`, whatever stands around the `match`.

The simplest way: treat every recursion that isn't the easy form as if `decreases n` were written, with `n` the parameter that gets smaller. Measures that have to be found are in [[measures-found-again]], the qualified name in [[qualified-recursive-call]].

## Done when

`wrong` above is refused at the definition or computes 0, and the three programs check.

The text before the move to K1: `git show legacy-final-2026-12:issues/fn-recursion-means-the-function.md`.
