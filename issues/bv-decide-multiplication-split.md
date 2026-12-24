---
title: bv_decide: send algebra to ring, bit-level leftovers to SAT
status: closed
labels: [bitvec,solver,tactics,feature]
area: tactics
created: 2026-11-17
updated: 2026-12-24
---

Products of two variables are out of reach for SAT (8-bit `x * y = y * x` is over a million hints). Goals that are algebra modulo `2^n` belong to `ring` over words. A combined tactic could normalize with `ring` first and send only the bit-level remainder (masks, shifts, comparisons) to `bv_decide`.

Parent: [[lrat-certified-bitvector-decision]].

## Log

- 2026-12-22: In K1, `lib/std/tactic/bv/sum.hthr` does the algebra for sums and constant factors before the solver runs. A product of two unknown words is one arbitrary word, with its factors put in order. Left: distributing over such products, for which K1's `ring` would have to work on words. It takes only `Nat` today.
- 2026-12-24: Closed: merged into [[bv-decide-goal-shapes]]. Same need: algebra first, bits after. ring works on words now, which was the missing piece.
