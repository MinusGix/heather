---
title: Ground expands a shared sum for every occurrence
status: open
labels: [ground,perf]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## Reproduce

Define `fn twice(x: ℕ) → ℕ { x + x }` and ask `by ground(twice)` for the monotonicity of a nest of these calls. A small case is

```hthr
import std::num::nat;
import std::tactic::ground;

fn twice(x: ℕ) → ℕ { x + x }
theorem grows(x, n: ℕ): twice(twice(x)) ≤ twice(twice(x + 1)) { by ground(twice) }
```

Use `scripts/capped target/release/heather check --root lib --profile target/sums.json` with the generated file. The unused input `n` was present in the first sweep. The benchmark omits it.

All five sizes checked on `master` at `1ab363b1e600165c73351bb27f336e1a42542938`. The elaborator cost doubled with each additional call near the end of the sweep. In the tactic, collecting unknowns traversed the same sum twice and trying possible values allocated an entire tree.

| Calls on each side | Master elaboration | Wave A before | Wave A kernel before |
| ---: | ---: | ---: | ---: |
| 16 | 1,195,203 | 1,194,741 | 14,268 |
| 18 | 4,735,977 | 4,735,467 | 15,934 |
| 20 | 18,893,583 | 18,893,025 | 17,600 |
| 21 | 37,768,866 | 37,768,284 | 18,433 |
| 22 | 75,518,517 | 75,517,911 | 19,266 |

## 🔴 ALSO FAILING ON MASTER

At `1ab363b1e600165c73351bb27f336e1a42542938`, run `scripts/capped target/release/heather wire --root lib` and replay the output with both kernels. The arena replayed all the entries. With the small kernel the following reached the step limit.

* With `x` alone, 1 of the 3 new declarations at 3, 6 and 12 doublings hit the growth test's 10 million steps, at 12.
* With `x, n`, 2 of the 4 at 4, 8, 12 and 16 hit 20 million, at 12 and 16.
* Replaying a file made on Wave A after fixing the elaborator still hit 100 million steps in 9 of 908 entries. For `f` the composition of 4, 16, 24 or 32 doubles, each of `f(x) ≤ f(x + 1)`, `f(x) < f(x) + 2` and `x ≤ f(x)` hit the limit at all but 4. Using a hypothesis `f(x) ≤ n` to prove `f(x) + x ≤ n + x` succeeded at all four sizes.

* For division, take `u` to be one fewer doubling than `f(x)`. At each of 4, 8 and 12 doublings try `f(x) / 2 = u`, `f(x) % 2 = 0` and `(f(x) + 1) % 2 = 1`. Three of the nine reached 5 million steps, all at 12. The arena checked all 901 entries.

* For `f(x) ≤ f(y)` given `x ≤ y`, the strict version given `x < y`, and the first given `x ≤ z` and `z ≤ y`, 3 of 6 reached 5 million steps. All three checked at 4 doublings and hit the limit at 12. The arena checked all 898 entries.

## Done when

Collect the unknowns of a shared sum once and keep sharing throughout the search for a counterexample. Each use must still contribute its value. Check the growth in steps and include the false inequality with an extra doubling on the left.
