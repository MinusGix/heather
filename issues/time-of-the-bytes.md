---
title: A bound for the instructions that the machine code runs
status: open
labels: [native,x86,feature]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`time_le` and `cost_le` speak of the compiler's language, before the optimizer or after it. That the machine code does the same is proved, but not how many instructions it takes. So "at most `12 * n + 3` operations" is a theorem, and "at most `c * n + d` instructions" isn't, though one sees in the listing that an operation is one or a few.

What is there: a run of the machine code is a value of `Eventually` ([Steps.hthr](../lib/x86/Thread/Steps.hthr)). It has a `step` for each instruction, and no number.

What it needs, in this order:

1. **A number in the claim about a run:** `Eventually` with "after at most `k` steps". `now` takes 0, and `step` one more than what follows. What is proved about runs, such as `Path::Leads`, has to hand it on.
2. **What an operation costs in instructions:** each lemma about the code of an operation says how many instructions that is. For the straight parts this is the length of the list. The plan of the registers adds moves, so its lemmas need it too.
3. **The theorem for all programs:** if the code after the optimizer has `code_time_le(p, better, most)`, where `p` has the prices from 2, then the bytes take at most `most` instructions. This is one theorem, and then each time that we have is about the bytes.

An instruction that a page fault starts again counts each time that it starts, so the number has to be about completed instructions.

[The model of a processor](../docs/native/processor-model-design.md) then says how instructions become cycles. That is a model and no theorem.

The first two are in `lib/x86` and `lib/native`. [The plan](../docs/native/counting-instructions-design.md) goes through all stages of the compiler with one example, and says which files each step touches.

## Done when

`find_byte` has a theorem about its object file: at most `6 * n + 4` instructions, as one counts them in the listing.
