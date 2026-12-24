---
title: A goal that is a field of a known instance is not opened
status: closed
labels: [elaborator,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

A goal that is a field of a known instance is shown and used as that field, and not as what the instance says:

```heather
import std::num;

class Shape(n: ℕ) { Round: (ℕ → ℕ) → Sort }
instance Shape(0) { Round := λ f => ∀ x: ℕ, x < f(x) }

theorem about(n: ℕ, inst shape: Shape(n), f: ℕ → ℕ, round: shape.Round(f)): 0 = 0 { Refl() }

theorem shown: 0 = 0 { about(0, λ x => x + 1, ?round) }                 // goal: 0.Round(|x| x + 1)
theorem used: 0 = 0 { about(0, λ x => x + 1, λ x => by omega) }         // checks
```

It should say `goal: ∀ x: ℕ, x < x + 1`. Whoever proves it can't know what to write from `0.Round(…)`. A tactic has the same trouble if there is nothing to introduce: with `Start := λ f => f(0) = 1`, `by omega` on `Start(λ x => x + 1)` is "unsupported goal or hypothesis (expected linear Nat arithmetic)", and `by ground` proves it.

## With `Loop::keeps`

`Loop::keeps` (`lib/std/loop.hthr`) is one theorem for all loops, and the instance for the kind of loop says what is to be proved. So the goals of every proof about a loop look like this:

```
goal: Pair<BitVec(64), u64>.Round(|i, a| a.toNat() == i)
```

in the place of

```
goal: ∀ i: u64, ∀ a: u64, i < n → a.toNat() = i.toNat() → (a + 1).toNat() = Succ(i.toNat())
```

`Loop::keeps` hides a part of this: `by ground` tries `start` and `end` if they are left out. But `start = by omega` fails, where the older rules took it.

After `λ i a h so_far =>` the goal is readable. In a loop over a word, the round is then still applied, `(|i, a, _| a + 1)(i, a, h).toNat()`, and `omega` takes that for an unknown number: it gives a counterexample to something true.

## Where to repair it

In `goal_by` of `crates/elab-v2-arena/src/goals.rs`, and where a goal is shown: while the head of a goal is a field of an instance that is known, put what the instance says in its place, and then compute the applications of a lambda (`beta`). Nothing else should be unfolded, since names such as `Found(xs, c, n)` are what one wants to read.

If a class could have parameters that the instance determines, the class could say this itself. The previous toolchain had them as `out` ([class-out-parameters](class-out-parameters.md)). In K1 only `Operator::Source` works that way (`finds_rest` in `instance.rs`).

## Done

2026-12-24. `stated` in `crates/elab-v2-arena/src/calls.rs` puts what the instance says in the place of such a field, everywhere in a goal, and computes the applications of a lambda there. A goal after `apply`, a goal or hypothesis in a message, and what a tactic or a `λ` gets all go through it. A field with a sign, such as `x ≈ y` or `x <= y`, stays as it is written, and so does a field of an instance that isn't known.

A name of a variable in the instance is lost: `∀ x: ℕ, x < f(x)` shows as `(n: Nat) -> n < …`. The kernel's terms have no names.
