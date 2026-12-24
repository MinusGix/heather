---
title: "Let a theorem call itself on something smaller, with `decreases`"
status: open
labels: [recursion, proofs, elaborator, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A proof by strong induction is a proof that calls itself on something smaller. A function can do that, with `decreases`. A theorem can't:

```heather
fn hf(n: Nat) → Nat decreases n { if 1 < n { hf(n - 2) + 1 } else { 0 } }
theorem hf_le(n: Nat): hf(n) <= n decreases n {
    rw(hf_eq(n));
    if h: 1 < n { have k: hf(n - 2) <= n - 2 := hf_le(n - 2); … } else { … }
}
```

    decreases on theorem is not supported yet

So for every function with `decreases`, the obvious proof about it can't be written the obvious way. The old checker accepted this form, and its library used it for most facts about such functions. Today one states the claim for all `m < n`, proves that by induction and instantiates it, or uses `measure_induction` from `lib/std/core/loop.hthr`.

It is refused in `crates/elab-v2-arena/src/lib.rs`, on purpose for now: a function's `decreases` also makes the equation `f_eq`, which a theorem doesn't need, since a proof is never unfolded. So a theorem needs less than a function does.

The planned `induct f(x)` will cover the case where the proof follows the function exactly. This one is for the rest: a proof with its own order.

## Also refused

- `fn f(mut xs: List<Nat>, n: Nat) → Nat decreases n { … }`: "mut parameter with decreases is not supported yet". `let mut a := xs;` in the body works.
- `depth 3` after a measure is read and ignored. It meant how many calls deep the compiled code may go. It should be an error now ([[forms-that-are-read-and-ignored]]).

## Done when

`hf_le` checks, and a theorem that calls itself on something that isn't smaller is refused with the condition that failed.
