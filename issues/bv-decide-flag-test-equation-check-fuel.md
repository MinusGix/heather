---
title: bv_decide: a Boolean equation on a CMP flag test checks out of fuel
status: open
labels: [bitvec,tactics,kernel,perf]
area: tactics
created: 2026-12-05
updated: 2026-12-05
---

`bv_decide` reads `condition_holds(AE, sub_flags(b, a))` (a CMOV/Jcc test on CMP's flags) as `!(b < a)`, and the solver refutes the claim, but the kernel runs out of fuel checking the proof of

```
theorem ae1(a, b: u64): condition_holds(AE, sub_flags(b, a)) = !b.unsigned_lt_bit(a) { by bv_decide() }
```

("the proof is right, but checks only with up to 8 times the budget"). The same test inside a select on a word (`sel(condition_holds(AE, sub_flags(b, a)), b, a) = max_if(a, b)`, `lib/_tests/std/tactic/bv_decide_borrow_tests.hthr`) and a lifted CMOVAE's register effect (`crates/cli/tests/native_lift_obj.rs`) are proved and checked quickly, so the cost is in how the bridge's conversion meets the bare Boolean equation: likely `sub_flags(…).cf` against `unsigned_lt_bit(…)` compared after both unfold into the borrow ripple at the laid-out words, rather than by `cf`'s projection first. Find which conversion is slow and either state the bridge so the projection reduces before the ripple, or teach the conversion to prefer it.

Parent: [[lrat-certified-bitvector-decision]]. Found beside [[bv-decide-borrow-bit-false-witness]].
