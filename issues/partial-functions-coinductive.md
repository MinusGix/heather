---
title: Functions and loops that may never end
status: open
labels: [design, termination, coinduction, native, lost-in-cutover, ask-minus]
area: language
created: 2026-10-31
updated: 2026-12-24
---

A function that may run forever can't be written as a function. `partial fn` had this meaning in the previous toolchain, and today the word is ignored ([[partial-fn-means-fn]]):

```heather
import std::core;
import std::num;
partial fn collatz(n: Nat) → Nat { if leb(n, 1) { 0 } else { collatz(next(n)) } }   // unknown name `collatz`
```

A `while` without a number that goes down is refused too ("nothing in this condition is a distance that could go down"). In the old toolchain it was allowed in a `partial fn`.

## What it should mean: two designs

1. **A tree of results.** Minus agreed on 2026-10-31 (`docs/language/partial-functions-design.md`): `partial fn f(x: A) → B` is a function `A → CoTree<B>(E)`. A function whose self-calls are all in tail position becomes `CoTree::iter`, any other `CoTree::rec`. Its theorems are about what it returns, and none mentions fuel. The library half is here: `lib/std/codata/coitree/rec.hthr` has `CoTree::rec`, `CoReturns`, `CoTree::rec_sound` (a property of all returned values), `CoTree::rec_total` (termination by a measure) and `CoTree::get`.
2. **A run.** `docs/language/outside-world-design.md` §9 proposes it since: a `while` without a reason to stop means `coinductive Run(S) { now: S, later: Run(S) }`, which shows the state at each step. For a server that is what one wants to talk about, and a tree of results shows nothing until it ends. The sketch in `examples/compiler-sketch/world.hthr` proves the basic laws (`ends_with`, `kept`, `copying_does`).

They answer different questions: the second is for loops, the first for functions that call themselves and return a value. So the proposal here is to take `Run` for `while`, and `CoTree::rec` for a `partial fn` with real recursion. Minus hasn't decided this.

In both, fuel stays only where a budget is part of the meaning, such as a tactic's search depth.

## Details that cost work before

- With effects `E`, a body with a bound self-call worked over the sum of calls and `E`, so adding one such call changed how every other command was written. Both shapes should be written over `E`, with the translation put in at each bind. The safety proof then needs a rule for a translated tree: it makes no calls.
- A function that only needs a harder termination argument is no customer. That is `decreases`.
- The first real customer was the evaluator in the kernel model, whose divergence is real ([[kernel-model]]).

Reusable: `git show legacy-final-2026-12:lib/_tests/std/itree/partial_fn_tests.hthr`.

## Done when

A `partial fn` that may not stop checks, a theorem about its results has no fuel in it, and one with a bound self-call and one without use the same spelling for a command.

The text before the move to K1: `git show legacy-final-2026-12:issues/partial-functions-coinductive.md`.
