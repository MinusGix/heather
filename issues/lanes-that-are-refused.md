---
title: "Some functions on lanes are refused: products of 32 bits, shifts, if, shorter lanes"
status: open
labels: [native-codegen]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`Lanes<A, n>` in a function becomes vector registers ([the design](../docs/native/vectors-in-the-source.md#the-second-row-of-registers)). Some functions on lanes are refused, although a processor could do them, or could do each lane on its own. The message names the expression:

    `read` can't make code for `|x: u32| x * x`: no instruction does this with all lanes at once

## What is refused

| In the source | What would do it |
| --- | --- |
| `x * y` on 32 and 64 bits, and with it `Words::dot_by` | `pmuludq`, which multiplies two words of 32 bits into 64. The encoder has it |
| `x * y` on bytes | longer lanes, the product of 16 bits, and shorter ones again |
| lanes that get shorter, as `x.resize(8)` | a mask, and `packuswb`, `packssdw` or `pshufd` |
| shifts by a constant | the word code is there with its proof (`shift_code_shows`). The operation and the reader's rule are missing |
| `x < y` and `x == y` on 64 bits | two comparisons of 32 bits |
| `if x < y { a } else { b }` for each lane | the answer as a mask, `pand`, `pandn` and `por` |
| `x.popcount()` | shifts and masks, as for one word |
| `x / y`, a function of one's own | each lane taken out, computed, and put back. That is slow, and always possible |
| a value that doesn't fill whole registers, as `Lanes<u32, 6>` | the last register has lanes that nobody looks at |
| `Lanes<Bool, n>` through a loop or a choice | at a label the two ways can have answers of different widths |

Answers from comparisons of different widths can't be combined either, for the same reason. In both cases the reason that is printed is wrong: "it needs a buffer as it was before it changed, or calls a function that changes a buffer with two that may be the same". `unfit` in `lib/native/object/outcome.hthr` says this for everything that `select` refuses.

## Order

Most of these need no new operation: an equation between functions on lanes is enough, proved for one lane, as `lanes::less` and `lanes::longer` in `lib/native/lanes_forms.hthr` are. New operations are shifts, `pmuludq`, shorter lanes, and masks for `if`. Each lane on its own comes last, so that nothing is refused, with a line in the output.

## Done when

Every function that compiles for one word compiles for lanes, and `Words::dot_by` in `lib/std/data/lanes.hthr` is in the race.
