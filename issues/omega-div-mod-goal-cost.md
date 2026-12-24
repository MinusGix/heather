---
title: "omega: division, remainders and large numbers"
status: open
labels: [omega, performance, arithmetic, lost-in-cutover]
area: tactics
created: 2026-09-25
updated: 2026-12-24
milestone: [tac-arith]
---

`omega` treats `n / 10` and `n % 10` as new unknowns with two bounds each. Where a proof needs that the
unknowns are whole numbers, it stops early and prints a "counterexample" to a true statement.
The old `omega` proved all of these, some of them slowly.

Tried on 2026-12-24:

| `by omega` | Today |
|---|---|
| `n / 10 / 10 = n / 100` | proved |
| `n < 256 ⊢ n / 16 < 16` | proved |
| `n / 10 % 10 = n % 100 / 10` | false "counterexample" with `n = 10` |
| `n % 1000 % 100 % 10 = n % 10` | false "counterexample" |
| `a % 6 = 0 ⊢ a % 3 = 0` | false "counterexample" with `a = 1` |
| `100 * (n / 100) + 10 * (n / 10 % 10) + n % 10 = n` | false "counterexample" with `n = 0` |
| `(a + 2^64) % 2^64 = a` for `a < 2^64` | false "counterexample" with `a = 0` |
| `18446744073709551616 + 1 = 18446744073709551617` | false "counterexample": both numbers are read as unknowns |
| `1234567 < 7654321` | "exhausted fuel or structural limit" |

## Wanted

- All rows pass.
- A number of any size is a number. `Refl()` already computes the sum above.
- "counterexample" is only printed after putting the values into the goal and the facts. If they don't
  refute it, the message says that the search stopped.
- The rows are tests, and a family with more and more `/` and `%` is in `crates/k1-bench`. The old `omega`
  needed 0.7 s to 3.5 s for the first rows, and its cost grew faster than the number of divisions.

The proofs about decimal digits and about word arithmetic modulo `2^64` need this.
Search that is complete for whole numbers: [[omega-dark-grey-shadows]].

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-div-mod-goal-cost.md`.

## Log

- 2026-12-24: A row where the divisor is an unknown, from `width_mod_lt` in `lib/std/cost/euclid.hthr`: `0 < b, b <= a ⊢ a % b + a % b < a` gives the false counterexample `a % b = 1, a = 2, b = 2`. `omega` knows `a % b < b` and `a % b <= a`. It also needs `a = q * b + a % b` with `1 <= q`, so that `b + a % b <= a`. That last fact is linear and could be given for every `a % b` when `b <= a` is known.
