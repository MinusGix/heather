---
title: "Lanes that don't fill whole registers are refused, and lanes with a place that isn't known"
status: open
labels: [native-codegen]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`Lanes<A, n>` in a function becomes vector registers ([the design](../docs/native/vectors-in-the-source.md#the-second-row-of-registers)). Every function on one word compiles for lanes. Two things are left, and the message names the expression in both cases:

| In the source | What would do it |
| --- | --- |
| a value that doesn't fill whole registers, as `Lanes<u32, 6>` | the last register has lanes that nobody looks at. `Shows` says already which lanes a register has (`p` of them), but `whole` asks that all registers are full |
| `x.lane(i)` with an `i` that is only known when the program runs | the lanes go to the stack, and one word comes back. Or `pshufb` on processors that have it |

## What could be faster

- **`x.popcount()`** goes one lane at a time, about 30 instructions for each. With shifts and masks, as for one word, it is about 12 for a register.
- **A shift with a sign of 64 bits** goes one lane at a time too. SSE2 has none, but two shifts, a mask and a comparison do it.
- **From 32 to 8 bits** takes 11 instructions for 16 words. A mask and `packuswb` twice would be 9, and less in a loop, where the mask is made once.
- **A product with a constant,** as `x.resize(64) * 31`, takes the eight instructions of any two words of 64 bits. One would do, since both sides are short. The reader's rule asks for two lanes that got longer.
- **The compiler's own steps.** One operation costs as much as one operation on words does, and `together` with an operation of one's own over 64 lanes is over the limit of 100 million steps for a proof.

## Done when

No function on lanes is refused, for any number of them.

## Log

- 2026-12-24: The fifth step is done. Shifts, `if` for each lane, shorter lanes, comparisons of 64 bits, products of every width, and answers of two widths have operations, and everything else goes one lane at a time. `dot_in_lanes` is in the race. The table above was much longer before.
