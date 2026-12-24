---
title: `2 * i + 1` and `2 * i + 2` in a heap are dearer with the optimizer's rule about sums than without
status: open
labels: [native, optimizer, perf]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

[What each rule promises and brings](../bench/results/gains.md) leaves out one rule at a time. `heapsort` is faster without `add_add`, `(x + b) + c` as `x + (b + c)`, in four runs out of four: by 0.8, 2.0, 1.3 and 0.6 cycles for a round. The last run was on a quiet machine, and is sure to 0.2. With the rule a round has half an instruction more. In `kruskal`, which has a heap too, the
instructions are the same story, and the times are too uncertain to say.

A guess at the reason: `(2 * i + 1) + 1` becomes `2 * i + 2`. Both are needed, and before the rule the second was one more than the first. Now both start from `2 * i`, which has to stay in a register beside them. The rule saves an operation in the expression and none in the program ([design, "One spelling"](../docs/native/compiler-design.md#the-graph)).

`mul_power` (`2 * i` as `i << 1`) also gives one instruction more there and in `base64`. `lea` could do `i * 2 + 1` at once, for machine code.

## Done when

The code of a round of `sink` is known with and without the rule, and either the rule keeps a sum that is there already, or this says why not.
