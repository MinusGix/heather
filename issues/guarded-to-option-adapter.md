---
title: f?(x) tests the missing proof and gives an Option
status: open
labels: [frontend, design, ergonomics, stdlib, lost-in-cutover]
area: language
created: 2026-08-14
updated: 2026-12-24
milestone: [lang-sequencing]
---

A function that needs a proof is the one worth writing: `need(n, h: 0 < n)`. If the caller doesn't know
that `0 < n`, they test it and get an `Option`. That works, but has to be written out:

```heather
import std::core; import std::num; import std::data;
fn need(n: Nat, h: 0 < n) → Nat { n }
fn long(n: Nat) → Option<Nat> { if h: 0 < n { Some(need(n, h)) } else { None } }
fn short(n: Nat) → Option<Nat> { need?(n) }
```

`long` checks. `short` says "unsupported expression", and was the same function in the old checker.

- `f?(x)` tests the last proof that is left out, and gives `None` if the test fails. Earlier proofs that
  are left out are searched as in any call.
- `xs.at?(i)` is the same for a method, and `xs.at?(i)?` leaves the function if it fails ([[question-mark-leaves-early]]).
- What is tested has a `Decide` instance, and compiled code runs that test. Minus, 2026-08-14: that
  a statement can be decided in principle doesn't mean that it is sensible to run.
- `Option::checked` in `lib/std/core/option.hthr` does this for a value.

With it, a library writes one function, the one with the proof. `List::head` and `List::last` and
others with an `Option` twin don't need the twin.

`When<P, T>` keeps the proof beside the value and is [[when-proof-conditional-option]].

## Done when

`short` checks, computes as `long` does, and `by read` compiles it.

The text before the move to K1: `git show legacy-final-2026-12:issues/guarded-to-option-adapter.md`.
