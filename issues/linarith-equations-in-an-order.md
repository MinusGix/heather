---
title: "`linarith` leaves out `x = y` in a plain order"
status: open
labels: [tactics,arith]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

In a class with only an `Order`, `linarith` looks for a chain of facts. It doesn't use an equation:

    import std::algebra::order;
    theorem t<A: Order>(x, y, z: A, h: x < y, k: y = z): x < z { by linarith }

It fails with `no chain of these gives x < z` and lists only `x < y`. With `k: y ≈ z` it works, and the
proof guide says so. `=` is stronger than `≈`, and in an order that decides equality it is what one has.

## Done when

`t` checks.
