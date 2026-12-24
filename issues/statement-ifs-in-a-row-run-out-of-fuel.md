---
title: "A dozen `if` statements in a row run out of steps"
status: open
labels: [elaborator, performance]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Statements `if` in a row, each changing a variable, take twice the work for each one more:

```heather
fn f(x: Nat) → Nat {
    let mut a := x;
    if a < 3 { a := a + 1; }
    if a < 4 { a := a + 1; }
    …
    a
}
```

Up to eight of them check in no time, ten take a little longer, and eleven give

    elaboration exceeded its limit (fuel). Split the declaration into smaller steps

With an `if` inside each `if`, six work and seven don't (2026-12-24). Forty `a := match b { … };` in a row are fine.

What follows an `if` is probably elaborated once for each branch. It should be elaborated once, over the value that the variables have after the `if`. A parser, an encoder or a state machine written in the plain style has more than twelve such lines.

The old checker had the same trouble with `return` in such a row ([[bind-in-non-tail-match-arms]] needs the same thing: one place where the branches meet).

## Done when

40 of these in a row check, also nested, with a time that grows in step with the number. One is in `crates/k1-bench/src/lib.rs`, so that `scripts/perf` watches it.
