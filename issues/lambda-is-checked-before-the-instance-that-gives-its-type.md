---
title: A lambda is checked before the instance that says what its type is
status: closed
labels: [elaborator,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

Without an expected type, a lambda is checked before the instance is found that says what its type is:

```heather
class Shape(n: ℕ) { Claim: Sort(1) }
instance Shape(0) { Claim := ℕ → Sort }

fn about(n: ℕ, inst shape: Shape(n), claim: shape.Claim) → ℕ { n }

theorem with_a_type: 0 = 0 { have x: ℕ := about(0, λ a => a = a); Refl() }           // checks
theorem with_a_binder: 0 = 0 { have x := about(0, λ(a: ℕ) => a = a); Refl() }        // checks
theorem without: 0 = 0 { have x := about(0, λ a => a = a); Refl() }                  // error: expected function
```

`let` does the same as `have`. Nothing is missing here: `Shape(0)` is known as soon as `0` is read.

## Where it comes from

`argument` (`crates/elab-v2-arena/src/lib.rs`) leaves the lambda for later, since the head of its type is a hole. `settle` then takes the arguments that were left, and checks this one although the hole is still open. The instances that are known already are only looked for (`resolve_known`) when the type of the whole call is compared with an expected one, and here there is none. So `settle` should call `resolve_known` before it takes an argument whose type waits for an instance.

## Where it was met

`Loop::keeps` (`lib/std/loop.hthr`), where the kind of the loop says what a claim about it looks like. `have kept := Loop::keeps(f::loop(n), λ i now => …, …)` fails, while a stated result or `Q = …` helps. In `bench/programs/checksum/checksum.hthr` the claim of the first loop stands there twice, the second time as `Q`. Without it, what the first loop leaves still has a hole when the second one needs it.

## Done

2026-12-24. `settle` looks for the instances that are known already before it takes such an argument.
