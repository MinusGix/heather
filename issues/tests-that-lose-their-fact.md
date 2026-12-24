---
title: An if without a name hides its test, and one on a Bool breaks decreases
status: open
labels: [elaboration, bug]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

In this file nothing is wrong, and both functions are refused:

```heather
import std::core; import std::num; import std::data;
fn need(i, n: Nat, h: i < n := by omega) → Nat { i }
fn a(i, n: Nat) → Nat { if i < n { need(i, n) } else { 0 } }

fn count(n: Nat, xs: List<Bool>) → Nat decreases len(xs) {
    match xs { Nil => n, Cons(x, rest) => count(if x { n + 1 } else { n }, rest) }
}
```

**In `a`, the proof that `need` leaves out doesn't see the test.** "`need` needs `i < n`. Nothing in scope proves it, nor
does `by omega`". With `if h: i < n { … }` it checks. So does `have p: i < n := by omega;` in the arm of the first form, and
`xs[i]` after `if i < len(xs)`. A test without a name should give its fact to a left-out proof too.

**In `count`, a test on a `Bool` variable breaks `decreases`.** "expected a choice", a sentence about the inside of the
checker (`chose` in `crates/elab-v2-arena/src/condition.rs`). It checks

- without `decreases`,
- with a test such as `if x < 3` instead of `if x`,
- with the `if` outside: `if x { count(n + 1, rest) } else { count(n, rest) }`.

A name, `if h: x`, doesn't help. The same comes from `let mut m = n; if x { m := m + 1; } count(m, rest)`, which is the
ordinary way to count something in a list.

## Done when

The file above checks, and is a test.
