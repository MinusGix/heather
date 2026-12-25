---
title: `rw(f)` doesn’t open a function whose value is a `match` on a list
status: open
labels: [tactics]
area: tactics
milestone: [tac-general]
created: 2026-12-25
updated: 2026-12-25
---

```heather
import std::data::list::list;
import std::num;

fn first(xs: List<ℕ>) → ℕ { match xs { [] => 0, [x, .._] => x } }
theorem a(xs: List<ℕ>): first(xs) = first(xs) + 0 { rw(first); ?a }      // rw found no `first(…)` in the goal that can take a step

fn color(b: Bool) → ℕ { match b { true => 0, false => 1 } }
theorem b(x: Bool): color(x) = color(x) + 0 { rw(color); ?b }             // opens it

fn half(n: ℕ) → ℕ { match n { 0 => 7, m + 1 => m } }
theorem c(n: ℕ): half(n) = half(n) + 0 { rw(half); ?c }                   // opens it
```

`first` doesn't call itself, so it should open like the other two. `with_calls` in `crates/elab-v2-arena/src/tactics/step.rs` writes a call of the function again wherever its recursion shows, and takes every match on a type with smaller parts for one.
So `first(xs)` is opened, and at once written as `first(xs)` again. A match is only a recursion if one of its arms uses what `with (ih)` names.

The way round is `match xs { … }` in the proof, or `by ground(first)`.

**Done when** `a` opens too, and `rw(len)` still says that `len(xs)` can't take a step.
