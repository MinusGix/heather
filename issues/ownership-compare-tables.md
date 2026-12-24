---
title: The ownership check could compare its table, and nobody would have to prove how it is made
status: open
labels: [ownership,native,performance]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

The check of ownership keeps a table of what is known of each name. About 6,100 lines
(`table_right`, `flow_right`, `named_right`, `calls_right` and `opened_right` in `lib/native/owning/proofs`) prove that each
step on the table claims no more than the rules allow. 1,470 more (`settles`) prove that a loop always comes to an end.

One theorem of 19 lines, `tells_weaker` in `check_right.hthr`, already says: if the comparison `tells` finds that a table
claims no more than given facts, then it is so. The check uses it at the start and at the end of a routine. If it were used
after every operation and at every loop, the steps on the table would need no proof. They would only make a proposal.

**Not to be done now.** What is there is proved and used. The owned block of
[`Vec`](../docs/native/push-to-memory.md) is to begin this way.

## What it costs

One comparison of a finished table with itself, in steps of the kernel (`what` on both sides, `tells` over all pairs of names):

| Names | Numbers only | All lent from one owner | Time |
| ---: | ---: | ---: | ---: |
| 10 | 0.65 million | 0.55 million | 0.01 s |
| 20 | 1.7 million | 1.3 million | 0.03 s |
| 40 | 6.2 million | 4.3 million | 0.1 to 0.15 s |
| 80 | not tried | runs out of steps (100 million) or of its limit | |

It grows with the square of the names, about 3,000 to 4,000 steps for each pair. For comparison: 1,000 operations on numbers
take 0.5 million steps in the whole check today. So comparing everything after each operation is out of the question.

What could work is to compare only what an operation touches:

- An operation writes one new row and one entry in some others. For the rest one has to see that it is the same row, and a
  theorem has to say once that then nothing new is claimed about it.
- The comparison should go through the rows, which only have what isn't apart, and not ask `know` for each pair.
- A loop needs the comparison of all owners. The mark `only(…)` keeps the others few.

## Done when

A prototype on the operations `lend`, `step`, `load` and `store` says how many lines are left and how many steps
`long_function` takes (`lib/native/owning/examples/programs.hthr`). Then it can be decided.
