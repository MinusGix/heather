---
title: "omega: complete for whole numbers"
status: open
labels: [proofs, elaboration, arithmetic, solver, lost-in-cutover]
area: tactics
milestone: [tac-arith]
created: 2026-08-27
updated: 2026-12-24
---

`omega` gives up on some true claims, because its search is over fractions with a few rounding steps:

```heather
theorem t(x, y: Nat, h: 3 * x = 5 * y + 1, a: 2 < x, b: x < 7): Empty { by omega }
```

    error: omega: unproved: Empty

There is no such `x`. The old checker had a complete procedure for this, CutSat, written and proved in
Heather. It is in the library today, `lib/std/tactic/arith/cutsat`, and no tactic uses it.

## Ways to close the gap

1. **Connect the proved CutSat.** It also handles `d ∣ e`, words, and compares a claim about whole numbers with the
   same claim about words that wrap (`diag`). In the old checker `bv_omega` went through it.
2. **Finish the search in Rust** (`crates/k1-omega/src/cutsat.rs`), with the kernel checking the result as now.
3. **Dark and grey shadows** of the Omega test: cheaper, and enough for most small systems.

One of them is enough. The first needs a way for a tactic written in Heather to see the goal
([[host-elaboration-interface]]).

## How often it matters

The old search without CutSat missed 91 of 20,000 generated systems with four inequalities (0.5 %). The first miss
came down to three inequalities whose only solution is `x = -5/2, y = 1`. Pugh's classic example passes today.

## Done when

The example passes, and generated systems are never answered with "unproved" within the limits
([[omega-property-testing]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-dark-grey-shadows.md`.

## From merged issues

- [[omega-bv-omega-cutsat-subsumption]]: The plan was a small fast `omega` in Rust for the modules that CutSat itself imports, and the proved CutSat for everything above. In December 2026 all 73 files that used `bv_omega` passed through it. Limits that it met: products of coefficients near `2^64`, and proofs with many steps needed a balanced tree of facts to check in time.
