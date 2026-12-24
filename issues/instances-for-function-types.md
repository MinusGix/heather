---
title: Instances for function types are never used
status: open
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
