---
title: Proofs that give only the main steps
status: open
labels: [tactics,grind,egraph,design]
area: tactics
milestone: [tac-general]
created: 2026-11-23
updated: 2026-12-24
---

A different way to write a proof: the author writes only the steps with an idea in them, and a small engine fills in the rest and shows what it did.
The sketch of November 2026:

```
proof {
    cite exp_rat_sub_lin(p, 1), exp_dev(h, p);
    waypoint p * p <= (k + g) * (k + g) <= k * k + 2 * g;
}
```

In a proof about the exponential function more than 80 % of the lines only moved casts, took conjunctions apart, passed on signs or chained steps.

The design is `docs/tactics/fact-graph-proofs-design.md`. It is an idea, not planned work. Much of it exists by now under other names: `calc` with
`linarith` between the lines, `have` with `by ground(…)`, and missing arguments that are found in scope. What none of them does:

- carry `<=` through functions like `=` ([[mono-failure-under-upcast-cost]]) and `≈` ([[egraph-setoid-path-algebra]]);
- take a list of theorems to use anywhere below, instead of naming them at each step;
- show the steps that it filled in, so that a reader can check the idea.

Try it on one proof of a page from `lib/std/analysis` before building anything: how many lines are left if those three worked?

The text before the move to K1: `git show legacy-final-2026-12:issues/fact-graph-proofs.md`.
