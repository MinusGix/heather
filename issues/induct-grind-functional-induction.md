---
title: induct_grind does not try functional induction, so an owned fn's lifted loop (f::run) is out of its reach
status: closed
labels: [tactics,proofs,ownership,ergonomics]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-04
---

Met by the union-find behavioral-proof stress test ([[owned-behavioral-proof-ergonomics]], 2026-12-04). An `owned fn`'s `while` lifts to a `decreases` function `f::run(state…)` (its measure a word's `toNat()`), and every property of the loop is an induction along it. `by induct_grind()` does not find that induction: it tries structural induction on variables only (`induct_on(p)` over the `List` parameter, then gives up: "no induction variable closed the goal"), so

```heather
theorem run_len(p: List<u64>, x, fuel: u64): uf_find::run(p, x, fuel).parent.len() = p.len() { by induct_grind() }   // refused
```

while functional induction plus `cs_grind` closes it at once:

```heather
theorem run_len(p: List<u64>, x, fuel: u64): uf_find::run(p, x, fuel).parent.len() = p.len() {
    induct uf_find::run(p, x, fuel); all_goals { by cs_grind() }
}
```

## Wanted
`induct_grind()` tries `induct f(x̄)` (docs/tactics: functional induction) at a call of a recursive or `decreases` function in the goal whose arguments are locals, before or alongside variable induction, and closes each arm with `cs_grind_with`, handing the arm's `ih` to the blackboard (an `ih` with premises the closers prove, as the reverted invariant premises of `run_spec` in lib/_tests/lang/ownership/owned_union_find_tests.hthr are).

## Done when
`run_len` above is `by induct_grind()`, and a probe pins an `ih` with a premise (the invariant) being discharged inside an arm.

## Log

- 2026-12-04: Implemented: induct_grind collects calls of functions with a functional induction principle (f::induct, lifted loops included) whose varying arguments are distinct locals, and tries induct f(x̄) at each (first when a candidate varies a non-inductible argument such as a u64 fuel). Each arm is carried along its case equation (induct_along), its IHs' premises are discharged by the leaf from the arm's facts, and the IHs go to cs_grind_with as lemmas. The native Congruence core now restates a goal at the deepest enclosed scope among its facts (a premise read off an IH lives at the IH's scope, before the reverted invariants). run_len is by induct_grind() (0.4 s); run_len_at pins a premised IH discharged inside an arm (0.4 s). Design: docs/tactics/blackboard-solvers-design.md §3.1a.
