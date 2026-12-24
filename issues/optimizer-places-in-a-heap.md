---
title: `2 * i + 1` and `2 * i + 2` in a heap are dearer with the optimizer's rule about sums than without
status: open
labels: [native, perf]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

[What each rule promises and brings](../bench/results/gains.md) leaves out one rule at a time. `heapsort` is faster without `add_add`, `(x + b) + c` as `x + (b + c)`, in four runs out of four: by 0.8, 2.0, 1.3 and 0.6 cycles for a round. The last run was on a quiet machine, and is sure to 0.2. With the rule a round has half an instruction more. In `kruskal`, which has a heap too, the
instructions are the same story, and the times are too uncertain to say.

**The reason, from the code of `sink`:** both ways take two sums, `2 * i + 1` and either `2 * i + 2` or one more than the first. The rest is the choice of the larger child behind them:

| With the rule | Without it |
| --- | --- |
| the children are in `r9` and `r8`, and the larger one has to be in `r8` | the first child is in `r8` already |
| `jb`, `mov r8, r9`, `jmp` | `jae`, `mov r8, r9` |

So a round has a jump more, or a move. The rule isn't wrong, and leaving it out for heaps would only be luck: another program gets the same from the other form. The plan of the registers could put the value that comes first in the arms where the label wants it, or turn the test around.

*Tried and taken back:* a rule isn't used if it goes past a value that is in scope already, for the same price. It is right as an idea, and changed no program of the race, since the first child isn't computed yet when the second is asked for.

## Done when

The larger child in `sink` is chosen with one jump and one move, with the rule. Then `gains.md` has no rule that costs something in `heapsort`.
