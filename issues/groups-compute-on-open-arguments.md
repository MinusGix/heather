---
title: Functions that call each other take a step on `Succ(k)` only by their equation
status: closed
labels: [recursion, elaborator, proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A function that calls itself on a part of its parameter takes a step as soon as the constructor is known. Two functions that call each other don't:

```heather
fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }
fn odd(n: Nat) → Bool { match n { Zero => false, Succ(k) => even(k) } }
theorem four: even(4) = true { Refl() }                       // checks
theorem next(k: Nat): even(Succ(k)) = odd(k) { Refl() }       // type mismatch
```

`even_eq(Succ(k))` proves the second one, so nothing is out of reach. But a proof has to name the equation where a proof about a single function needs nothing, and it often
needs a `have` with the type written out, because the right side of `even_eq` is the whole `match`.

The reason: all groups are compiled as one recursion on a number (`crates/elab-v2-arena/src/decreases/group.rs`), and that number isn't known for `Succ(k)`. The same holds for any function with a measure.

## What should happen

If every call in the group is on a part of the parameter, the kernel's own recursor can do it. On one type, `even` and `odd` are two results of one recursion on `n`, a pair. On the types of a `mutual` block, the
recursor already has a case for each type. The equations stay as they are, and `Refl()` proves them.

A group that needs a measure can't have this.

## Done when

`next` checks by `Refl()`, also for `size` and `count` in `crates/k1-cli/tests/together.hthr`.

## Log

- 2026-12-24: Done, in `crates/elab-v2-arena/src/decreases/parts.rs`. One use of the kernel's recursor gives the results of all functions of the group, so `next`, `size` and `count` check by `Refl()`. A call can be on a part of a part too, as in `Succ(Succ(k))`: then the recursion also hands on the results for everything smaller. It works for types of a `mutual` block, types with parameters or an index, types with functions in them, theorems, and parameters that change. `crates/k1-cli/tests/together_parts.hthr` has one example of each. Such a group has no measure any more, so a type without a size will do.
- A number is still needed if a call keeps the value (`same(n) = smaller(n) + 1`, and the parser with fuel in `together.hthr`), if a call isn't on a part (`n / 2`), if the functions recur on parameters of unrelated types, or if a `match` with calls in its arms is on something other than a field itself, such as `k(0)` for a function `k`. A `decreases` that is written is used as before.
