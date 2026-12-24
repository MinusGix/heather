---
title: `2 * i + 1` and `2 * i + 2` in a heap may be dearer with the optimizer's rules than without
status: open
labels: [native, optimizer, perf]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

[What each rule promises and brings](../bench/results/gains.md) leaves out one rule at a time. In `heapsort` and `kruskal`, which both have a heap, `add_add` is on the losing side in three runs out of three:

| Without `add_add` | run 1 | run 2 | run 3 | instructions |
| --- | --: | --: | --: | --: |
| `heapsort` | -0.79 | -1.96 | -1.32 | -0.47 |
| `kruskal` | -1.02 | -0.18 | -1.41 | -0.47 |

These are cycles for a round. Negative means that the program is faster without the rule. Each single run is about as large as its noise (0.7 to 2.2), so this isn't sure, but the instructions are: with the rule a round has half an instruction more.

A guess at the reason: `(2 * i + 1) + 1` becomes `2 * i + 2`. Both are needed, and before the rule the second was one more than the first. Now both start from `2 * i`, which has to stay in a register beside them. The rule saves an operation in the expression and none in the program ([design, "One spelling"](../docs/native/compiler-design.md#the-graph)).

`mul_power` (`2 * i` as `i << 1`) also gives one instruction more there and in `base64`. `lea` could do `i * 2 + 1` at once, for machine code.

## Done when

The code of a round of `sink` is known with and without the rule, and either the rule keeps a sum that is there already, or this says why not.
