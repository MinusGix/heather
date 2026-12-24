---
title: "norm_num: decide any claim about closed numbers"
status: open
labels: [tactics, arith, float, lost-in-cutover]
area: tactics
milestone: [tac-arith]
created: 2026-10-27
updated: 2026-12-24
---

A claim without variables should be decided by one tactic, whatever its numbers are. The old `norm_num` did that for
`Nat`, `Int`, `Rat` and finite floats, and `intervals` proved bounds such as `exp(1) < 2.72` from boxes.
Both names are gone, and people have to know which of the others happens to work:

| Claim | Today |
|---|---|
| `18446744073709551616 + 1 = 18446744073709551617` | `Refl()` works, `omega` prints a false counterexample |
| `3 * 5 = 15` | `Refl()`, `ring` and `omega` work |
| `123456789 * 987654321 = 121932631112635269` | `Refl()` works, `omega` only with `std::num::facts`; `ring`: "exhausted its rewrite or kernel budget" |
| `7 < 100` | `omega` works, `decide` says "false or unsupported goal" |
| `1234567 < 7654321` | `omega` works with `std::num::facts`, and says "exhausted fuel" without |
| `0 < 1` in an ordered ring | `linarith` works |

## Wanted

One name, `norm_num`, that proves each of these, and `=`, `≠`, `<`, `<=`, `≈` between closed numbers of `Nat`, `Int`, `Rat`, words
and floats. If the claim is false it says so and shows both values.

For floats: `=` compares the parts (sign, exponent, magnitude) and doesn't unfold the record, and the comparisons of IEEE 754 and facts
about a float that is known to be finite are decided too.

The proved engine is `lib/std/tactic/arith/norm_num`, and nothing uses it. Bounds of real functions are
[[interval-evaluation-budget]].

The text before the move to K1: `git show legacy-final-2026-12:issues/norm-num-float-values.md`.

## From the audit of 2026-12-24

- The audit counts `norm_num` 92 times in 5 files and `intervals` 66 times in 7. `lib/std/tactic/arith/norm_num.hthr` has proved parts that nothing uses.
