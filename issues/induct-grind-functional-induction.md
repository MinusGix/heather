---
title: induct_grind does not try functional induction, so an owned fn's lifted loop (f::run) is out of its reach
status: open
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
