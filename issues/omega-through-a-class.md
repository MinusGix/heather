---
title: "`omega` doesn't see through `≈` and `<` of a class at ℕ"
status: open
labels: [tactics,arith]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

In an instance for ℕ the fields are stated with the class's own `≈`, `<` and `<=`. `omega` refuses them as goals or leaves
them out as hypotheses:

    import std::algebra::order;
    import std::algebra::binomial;
    instance Order<Nat> {
        lt := λ m n => m < n,
        le := λ m n => m <= n,
        lt_congr := λ m m2 n n2 h g k => by omega,
        …
    }

`lt_congr` fails with a counterexample, because `g: m ≈ m2` isn't used. `le_antisymm` and `lt_split` fail with
`unsupported goal or hypothesis`. `lib/std/finite/compare.hthr` first states the facts with `=` and `<`, by `have ex: m = m2 := g;`.

## Done when

The three fields in `lib/std/finite/compare.hthr` are `by omega`.
