---
title: A wrong argument is blamed on the whole theorem, or on the next `apply`
status: open
labels: [elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

If an argument has the wrong type, and the parameter's type is given by a `_`, Heather blames the whole theorem and doesn't say what was expected:

```heather
import std::core;
import std::num;

theorem pos(x, y: ℕ, on: x < y): 0 < y - x { sub_pos(_, _, on) }
```

```
error: type mismatch
theorem pos(x, y: ℕ, on: x < y): 0 < y - x { sub_pos(_, _, on) }
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

`sub_pos` is about rational numbers. With `sub_pos(x, y, on)` the message says so: "expected: Rat, found: Nat", at `x`.

After a `let` it is worse, since the blame falls on something else. Here `apply` is right, and the line before it is wrong:

```heather
import std::cost::run;

theorem either(b: Bool, x, y, z: ℕ, h: x <= z, k: y <= z, on: x < y): (if b { x } else { y }) <= z {
    let some := sub_pos(_, _, on);
    apply either_branch(_, λ(r: ℕ) => r <= z);      // error: nothing is left to prove after `either_branch`
    ?yes := λ _ => h;
    ?no := λ _ => k;
}
```

In a proof of 30 lines this took me five attempts to find.

## Cause

Not looked for in the code. The comparison of `x < y` in `ℕ` with `?x < ?y` in `Rat` seems to be put off, and nobody comes back to it with its place.

## Done when

Both say at `on` that `x < y` in `ℕ` isn't one in `Rat`.
