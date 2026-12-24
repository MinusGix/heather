---
title: A function can call itself only in a match that is its whole body
status: closed
labels: [elaboration, recursion, design, lost-in-cutover]
area: language
created: 2026-09-25
updated: 2026-12-24
---

A function that calls itself should be accepted wherever the recursion clearly ends. Today the call is known only in the arms of a `match` on a parameter, if that `match` is the whole body. Everywhere else it needs a `decreases`.

The dangerous half of this is repaired (2026-12-24). Outside those places the name was looked up like any other, so this checked, with the library's `half`:

```heather
import std::core; import std::num; import std::data;
fn half(n: Nat) → Nat { if 1 < n { half(n - 2) } else { 0 } }
theorem wrong(): half(9) = 3 { Refl() }
```

Now a declaration's own name is the declaration itself, in its type, its body and its proof, also as `T::half`, as `n.half()` and in the arguments of a tactic. Where no recursion is recognized it is refused with a message that offers `decreases` and the full path of the other function. `Elab::is_own` decides, and `crates/k1-cli/tests/meanings.rs` has the cases.

In `lib/` 28 declarations in 19 files relied on the old meaning, such as `BitVec::mul`, which called `mul` for the one on numbers. All of them did mean the other one, and write its full path now.

## What is refused though it is fine

```heather
fn u(n, x: Nat) → Nat { let y := x + 10; match n { Zero => y, Succ(k) => u(k, x) } }
fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }
fn halves(n: Nat) → Nat { match n { Zero => 0, Succ(k) => match k { Zero => 0, Succ(l) => halves(l) + 1 } } }   // expected Sigma
```

All three check with `decreases n`. The third checks also as `Succ(Succ(l)) => halves(l) + 1`, and its message says nothing useful. The old checker took `match` inside a `let` or a second `match` on a part.

## What should happen

A recursion on a part of a parameter needs no `decreases`, whatever stands around the `match`. The simplest way: treat every recursion that isn't the easy form as if `decreases n` were written, with `n` the parameter that gets smaller.
Measures that have to be found are in [[measures-found-again]], the qualified name in [[qualified-recursive-call]].

## Done when

The three programs check.

The text before the move to K1: `git show legacy-final-2026-12:issues/fn-recursion-means-the-function.md`.

## Log

- 2026-12-24: Done. The recursion is on a part of a parameter wherever the `match` stands, or by a number that is searched for. The three programs are in `crates/k1-cli/tests/recursion.hthr`, and what is refused is in `recursion.rs`.
