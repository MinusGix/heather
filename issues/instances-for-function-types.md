---
title: Instances for function types are never used
status: closed
labels: [elaboration,classes,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

An instance can say how to treat `P → Q`, and it is never used:

```heather
import std::core;
class Known(P: Sort) { proof: P }
inst fn known_unit → Known(Unit) { Known::mk(()) }
inst fn known_implies(implicit P, Q: Sort, inst q: Known(Q)) → Known(P → Q) { Known::mk(λ _ => q.proof) }
fn auto(P: Sort, inst k: Known(P)) → P { k.proof }
theorem top(A: Sort): A → Unit { auto(A → Unit) }     // error: no instance
```

The same with `∧` in place of `→` works. My reading of `crates/elab-v2-arena/src/instance.rs`: a subgoal has to be smaller than the goal, and `weight` counts only applications. A function type has size 1,
so nothing below it is smaller, and the search stops. I didn't confirm that by changing it.

It matters for reading a goal into data ([the design for tactics](../docs/metaprogramming/tactics-in-heather-design.md)): a statement with an arrow inside can't be read, and the examples put the top arrow into the theorem.
Also there: the search is at most 24 deep, so a list with more unknowns than that is "unsolved", without a word about the limit.

## Done when

- `top` checks, and so does an arrow inside of an `∧`.
- A search that stops at its depth says so.

## Resolution

The reading was right. `weight` and `unfolded_weight` now count both sides of `P → Q`, so an instance for a function type can need instances for its parts. The library was affected too: `Decide::imp_dec` is an instance for `P → Q`,
and `if d: a = b → b = a` was still refused with "no `Decide` instance". It is accepted now.

A search that stops at its depth says "the search stops after 24 instances that need one another", instead of claiming that there is no instance. The limit itself is as it was, so a list with more unknowns than that still can't be read.

Checking `lib/std` costs the same: `scripts/perf diff` shows 6 of 17414 declarations with a few steps more, and 7 of 19333 in the x86 model.

A search for a type that isn't known, such as `Decide<?>`, uses up all its steps. It did before as well, because of the instances for `∧` and `∨`. Commit 87f305383 (on `claude/blissful-goodall-qb1x8u`) ends that, and was tried together
with this change. The tests are `instances_for_function_types` in `crates/elab-v2-arena/tests/check.rs` and a line in `a_measure_says_why_it_was_refused` in `crates/k1-cli/tests/diagnostics.rs`.

Not done: an instance for `∀ x: A, P(x)` with a parameter `inst q: (x: A) → Known(P(x))` can be declared, and is never found. The search doesn't go under a binder ([the design](../docs/metaprogramming/tactics-in-heather-design.md), stage 4).
