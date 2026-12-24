---
title: A hole hides the error before it, or makes one of its own
status: open
labels: [diagnostics,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

While a proof has a hole, the message is about the hole, also when something before it is wrong:

```heather
import std::core; import std::num; import std::algebra;

theorem a(n: ℕ): n = n { have wrong: 1 = 2 := Refl(); ?rest }
```

    error: unsolved hole `?rest`
      goal: n == n
      context:
        n: Nat
        wrong: 1 == 2

So one works on `?rest` with a fact that is false. The error at `Refl()` comes when the last hole is filled, which may be an hour later. It happened
while writing `lib/std/cost`.

The other way round, a hole can make an error of its own:

```heather
struct Bound<K: OrderedRing>(f: ℕ → K) { factor: K, start: ℕ, bound: (n: ℕ) → start <= n → f(n) <= factor }
fn b<K: OrderedRing>() → Bound(λ n => K.of_nat(0)) { Bound { factor: 1, start: 0, bound: λ n le => ?rest } }
```

    error: no instance

It points at the `0` of `start: 0`. With `by linarith` for `?rest` the function checks, so nothing is wrong with the `0`. The goal at the hole isn't shown.

## What should happen

- A step that failed is reported before the holes that come after it, or together with them ([[check-reports-every-error]]).
- A number whose type isn't known yet waits, as it does without the hole, and the message shows the goal of `?rest`.
