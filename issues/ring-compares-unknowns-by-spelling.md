---
title: "ring: two unknowns with equal parts are one"
status: open
labels: [tactics,arith,proofs]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

`ring`, `linarith` and `omega` take what they can't read as an unknown. Two unknowns are the same only if they are written the same,
even if `ring` itself proves that their parts are equal:

```heather
import std::core; import std::num; import std::num::facts; import std::algebra; import std::data::list::list;

theorem arg<K: OrderedRing>(f: ℕ → K, a: ℕ): f(a + 1) ≈ f(1 + a) { by ring }
theorem step<K: OrderedRing>(f: ℕ → K, a: ℕ): f(a + 1) ≈ f(Succ(a)) { by ring }
theorem base<K: OrderedRing>(x, y: K, j: ℕ): (x + y) ^ j ≈ (y + x) ^ j { by ring }
theorem cast<K: OrderedRing>(m, j: ℕ): K.of_nat(Succ(m)) ^ j ≈ (K.of_nat(m) + 1) ^ j { by ring }
theorem zero<K: OrderedRing>(j: ℕ, h: (0: K) ^ j <= 1): K.of_nat(0) ^ j <= 1 { by linarith(h) }
theorem list<K: OrderedRing>(x: ℕ, more, rest: List<ℕ>):
    K.of_nat(len(Cons(x, more)) + len(rest)) ≈ K.of_nat(len(more)) + K.of_nat(len(rest)) + 1 { by ring }
theorem last<K: OrderedRing>(j: ℕ, f: ℕ → K): ∑ i < j + 1, f(i) ≈ (∑ i < j, f(i)) + f(j) { by ring }
theorem nat(f: ℕ → ℕ, a: ℕ): f(a + 1) = f(1 + a) { by omega }
```

None of them checks. The messages are of the form

    error: ring failed: the two sides differ by ((x + y) ^ j) - ((y + x) ^ j)

`K.of_nat(len(Cons(x, more)))` alone is opened, and so is `∑ i < Succ(j), f(i)`. Only a sum around the first, or `j + 1` for `Succ(j)` in the
second, stops it.

The arguments of an unknown could be brought to their normal form before it is looked up in the table, with a congruence step in the proof.

It showed up in `lib/std/cost/growth.hthr`, for powers whose base is a cast.

`ring` on ℕ, which takes no unknowns at all, is [[k1-ring-opaque-atoms]]. The spelling `Succ(j)` against `j + 1` goes away with a decision in
[[k1-math-notation]].

## Done when

The eight theorems check.
