---
title: apply doesn't take from the goal what it says about a value
status: closed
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

## Plan

Read in the code on 2026-12-24, and not built. Whoever begins says so here.

**Today.** `with_goals` in `crates/elab-v2-arena/src/goals.rs` checks the call against the goal, and only then looks for what is left out. So the solver gets `?Q(t) = goal` at once. `assign` in `solve.rs` can solve that if `t` is a variable, or a field of one. For any other `t` the equation waits until the end, and then the error is "blocked conversion" at the whole theorem.

**What is there already.** `set_aside` in `solve.rs` puts a variable in place of a term, everywhere and under binders. It is what makes fields of variables work. `choice_in` in `condition.rs` goes through a goal in the same way to find a test.

**The steps,** all in `apply`, so that no other call changes its meaning:

1. Read the call *without* the goal. Each argument that is missing before the result that `f` declares becomes a goal. This also closes [[apply-leaves-no-goals-if-the-goal-has-an-arrow]].
2. If the result is `?Q(t₁, …)`, with a parameter of `f` that is still open, and some `tᵢ` isn't a variable: find `tᵢ` in the goal. If it has open parts, as `Loop::run(l, ?s)` has, the match fills them.
3. `Q` is the goal with a variable in place of `tᵢ`. It is checked as a type, since something in the goal may need that `t` is this very term.
4. In all other cases compare the result with the goal, as today. If step 1 doesn't fit, try the call as it stands.

**Which one, if several fit?** Not the first that one meets. A program with two loops has the first inside of the second:

```heather
fn twice(n: ℕ) → ℕ {
    let mut a := 0;
    for i in n { a := a + 1; }
    let mut b := a;
    for i in n { b := b + 1; }
    b
}
// after rw(twice):   Loop::run(twice::loop(n), (0, Loop::run(twice::loop(n), (0, 0)))) == n + n
```

Here it is even the same loop. The first loop of the program is the one whose start has no other loop in it, so: **take a match that has no other match inside.** If there are several such, name them and ask for the argument. All places where this one occurs are replaced, also `.fst` and `.snd` of it.

**Messages,** each at `apply`:

- `apply Loop::keeps`: the goal says nothing about `Loop::run(cat::loop, _)`. It has `cat(disk, names, out, errors)`, which `rw(cat)` opens.
- `apply Loop::keeps`: it could be about `Loop::run(…)` or `Loop::run(…)`. Write which, as `s = …`.
- If step 3 fails: the goal needs that this is `t`, and the part of the goal that does.

**Tests,** by [how generated terms are tested](../docs/testing-generated-terms.md): `t` closed, with variables, and with open parts. `t` once, twice, under a binder, and not at all. Two loops, one after the other and side by side. A goal with an arrow. A goal where the types depend on `t`. An `apply` that works today, for each kind that the library has.

**The risk** is step 1. The library uses `apply` in many places, and some may lean on the goal to find an argument that isn't a proof. So the goal still has to help in step 4 before anything is reported as missing. One run over the library shows it.

Lean has this as `elab_as_elim`, and Rocq as `elim using`.

## Done when

`found` checks with `Refl()` and `λ m ih => by ground(ih)`, and `root_is` in the sketch says only once what it proves.

## Done

2026-12-24, in `call_for` of `goals.rs`. It differs from the plan in three points:

- Only a theorem that ends in such a `Q(t)` is read without its goal (`ends_in_its_own`). So nothing changed for any other `apply`, and the library checked at once.
- If nothing is known of `t`, as for `apply Nat::rule;`, it is the only variable of that type in the goal. If there are several, the message asks.
- A goal that has a proof below isn't searched for first. `by ground` spent all the steps of `checksum` on a start that stood three lines below.

**Left:** if the goal needs that this is `t` only inside a `Refl()`, as `P(2 * n, Refl())` for a `P(k, 2 * n = k)`, there is no message. The goals show `P(0, Refl())`, which nobody can prove. The same is true for `rw`.
