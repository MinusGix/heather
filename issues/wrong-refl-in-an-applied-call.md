---
title: A wrong `Refl()` in a call that is applied says only "K1 rejected declaration"
status: open
labels: [tactics,errors]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

If the call around `Refl()` is itself applied to something, a wrong `Refl()` isn't noticed where it stands:

```heather
import std::core;
fn is_zero(n: Nat) → Bool { match n { Zero => true, Succ(_) => false } }
theorem small({ n: Nat }, h: is_zero(n) = true): n = n → n = n { λ e => e }
theorem no(e: 3 = 3): 3 = 3 { small(Refl())(e) }
```

    error: K1 rejected declaration
    theorem no(e: 3 = 3): 3 = 3 { small(Refl())(e) }
                                ^^^^^^^^^^^^^^^^^^^^

`n` is known only from `e`, after `Refl()` was read, and the equation isn't looked at again. Without `(e)`, so with `theorem no: 3 = 3 → 3 = 3 { small(Refl()) }`, the message is the good one:
"`Refl()` proves an equality only when both sides compute to the same value", at `Refl()`, with both sides.

This is the message of every solver that is written in Heather when it finds nothing, since such a solver is called as `sets([P, Q], Refl())(facts)`
([the design](../docs/metaprogramming/tactics-in-heather-design.md)). One can't tell from it that the solver gave up, and not that the kernel is wrong.

## Done when

The example has the good message, at `Refl()`. Equations that wait for an unknown are compared once more when the declaration is finished.
See also [[conversion-fuel-failure-says-where]], for terms that the kernel refuses.

## Log

- 2026-12-24: Without a call that is applied, too: in `Loop::keeps(count::loop(t), λ i => Before(t, i), 0, Q = …, start = Before { same: Refl() }, …)` with `same: t = take(t, i.toNat()) ++ drop(t, i.toNat())`. `take(t, 0)` is stuck at the unknown `t`, so `Refl()` is wrong, and the message is "K1 rejected declaration" at the theorem. With `start = (Before { same: Refl() }: Before(t, 0))` it is the good one.
