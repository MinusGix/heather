---
title: "Let a theorem call itself on something smaller, with `decreases`"
status: closed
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

## Log

- 2026-12-24: `lib/std/cost` has three such proofs. `merge_rule` and `merge_sort_rule` in `merge_sort.hthr` state the claim for all inputs with `len(xs) < n`, prove that by induction on `n`, and instantiate it. `search_from_cost` in `binary_search.hthr` carries an extra `n` with `size < n` in its statement. The two rules are the induction principles of `merge` and `merge_sort`, written by hand, so `induct merge(f, xs, ys)` ([[induct-through-result-matches]]) would replace them.
- 2026-12-24: `lib/std/number` has six functions with `decreases` (`gcd`, `bezout`, `factor_from`, `prime_factors`, `sieve_from`, `fast_pow`). Each proof about
  one either repeats its statement for `Nat::strong_induction(λ n => …, λ n smaller => …, n)`, or recurses on a number that is only there to
  bound it, such as `gap` in `factor_from_least` and `size` in `mem_sieve_from`. The second form has two limits of its own:

    - A theorem calls itself only when the `match` on its argument comes first. `theorem t(gap, n: ℕ): 0 <= n { match nat_le_dec(5, n) { Inl(h) => nonneg(n), Inr(h) => match gap { 0 => nonneg(n), k + 1 => t(k, n) } } }` says "unknown name `t`".
    - What the recursion goes over can't be implicit: `theorem imp({ n: ℕ }, h: 0 <= n): 0 = 0 { match n { 0 => Refl(), k + 1 => imp(nonneg(k)) } }`.
- 2026-12-24: Done: `hf_le` checks, with `decreases n` and without it. `t(gap, n)` and `imp` from the log above check too, and so does a `mut` parameter. `depth 3` is an error.
