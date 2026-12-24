---
title: apply doesn't take from the goal what it says about a value
status: open
labels: [elaborator,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

A theorem such as induction ends in `Q(n)`, where `Q` is what one wants to prove about `n`. `apply` doesn't find `Q`, although the goal says it:

```heather
import std::core;
import std::num;

theorem Nat::rule({ n: ℕ }, { Q: ℕ → Sort }, zero: Q(0), next: ∀ m: ℕ, Q(m) → Q(Succ(m))): Q(n) {
    match n {
        Zero => zero,
        Succ(m) with (ih) => next(m, ih),
    }
}

theorem found(n: ℕ): n + 0 = n { apply Nat::rule; ?zero := ?a; ?next := ?b; }
```

```
error: blocked conversion
theorem found(n: ℕ): n + 0 = n { …
goal of ?a: ?1
goal of ?b: (m: Nat) -> ?1 -> ?1
```

With `apply Nat::rule(n = n, Q = λ m => m + 0 = m)` the goals are `0 + 0 == 0` and `m + 0 == m -> Succ(m) + 0 == Succ(m)`. So one writes the goal down a second time, as a function.

## Where it hurts

In every proof about a loop. The rules in [loop.hthr](../lib/std/core/loop.hthr) end in `Q(Loop::run(l, s))`, and the goal has `Loop::run(root::loop(…), (parents, (x, n)))` in it. In
[root.hthr](../examples/loops-sketch/root.hthr) and [search.hthr](../examples/loops-sketch/search.hthr) the second `λ` of the rule is the claim of the theorem once more, with positions in place of names.
With `Q` from the goal, `apply Loop::keeps(…)` would have a goal `?end` for what comes after the loop, and a program with two loops would be proved in its own order.

## A way to do it

When the conclusion is `Q(t)`, `Q` is a parameter that nothing else fixes, and `t` isn't a variable of the theorem's own:

1. Find out what `t` is, from the arguments, or as the only term in the goal that fits its form (`Loop::run(_, _)`).
2. `Q` is the goal with this term replaced by a variable, everywhere.
3. If it doesn't occur, say so: "`apply Nat::rule`: the goal doesn't mention …".

`rw` does the second step already, for the left side of an equation. Lean has it as `elab_as_elim`, and Rocq as `elim using`.

The error above should also be at `apply`, and not at the whole theorem.

## Done when

`found` checks with `Refl()` and `λ m ih => by ground(ih)`, and `root_is` in the sketch says only once what it proves.
