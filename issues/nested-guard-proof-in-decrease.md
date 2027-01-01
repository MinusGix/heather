---
title: A decrease loses the inner condition when it uses the outer proof
status: closed
labels: [omega,decreases]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

In a clean checkout of `master` at `1ab363b1e600165c73351bb27f336e1a42542938`, one of three inputs failed. The same input failed on `perf/100x-wave-a` at `d110ca07b`. Run `scripts/capped target/release/heather check --root lib` on this file.

```heather
import std::word;

fn walk_down(n: ℕ, read: (i: ℕ) → i < 100 → ℕ) → ℕ decreases n {
    if n == 0 {
        0
    } else {
        1 + walk_down(if low: n < 100 {
            if read(n, low) = 0 { n - 1 } else { n - 2 }
        } else { 0 }, read)
    }
}
```

At the call, `omega` suggests that `n = 1` and the result of the inner choice is 1. Both arms equal zero at that input. With `n = 1` for the inner condition, either keeping or omitting the name `low`, both versions check.

## Done when

Check the nested case with its proof argument and still reject it if either inner arm calls `walk_down` with the same number. Keep [the scaling case](repeated-decrease-below-guards.md) in the comparison.

## Checked on perf/100x-wave-a

In a proof of decrease, choosing the outer arm gives its fact a local variable. That changes the argument of `read`, so the next test can look different from the saved one. After a split the elaborator can now read the next test from the goal, just as it does for `if _`.

All three versions check. Changing either inner arm to `n` gives a counterexample at `n = 1`, with the value of `read` zero or one respectively. [The recursion test](../crates/k1-cli/tests/recursion.rs) checks both refusals. [The goals test](../crates/k1-cli/tests/goals.hthr) also passes two facts from nested conditions to a third test.
