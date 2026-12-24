---
title: "Veltkamp's splitting: the algorithm, and subnormal inputs"
status: open
labels: [mathematics, floating-point, lost-in-cutover]
area: mathematics
milestone: [math-float]
created: 2026-11-01
updated: 2026-12-23
---

Veltkamp's algorithm splits a float into a high and a low half with three operations and a
constant: `g = C·x`, `d = x - g`, `xh = g + d`, `xl = x - xh`. Dekker's product and every
exact product without `fma` begin with it.

The previous library proved it for a normal `x` (`Finite::veltkamp`). Today
`lib/std/float/eft.hthr` proves that a split exists (`eft_split_signed`), and not that these
three operations compute it. The exact sums and products are back (`fast_two_sum`,
`two_sum`, `two_product`).

1. **Bring back the normal case.** Old file:
   `git show legacy-final-2026-12:lib/std/num/float/eft.hthr`, the lemmas `vk_*` and
   `Finite::veltkamp`.
2. **A subnormal `x`, never written.** The statement still holds, but the proof's first step
   doesn't: `C·x >= half·2^(c+s+1)` needs a significand of at least `half`. Either read `x`
   at its own leading bit, since a subnormal is a normal number of a wider exponent range,
   or split on whether `C·x` is itself subnormal: then `g = C·x` exactly, and `xh = x` and
   `xl = 0` may follow by computing. Low priority: Dekker's product excludes underflow.

Design: `docs/library/floating-point-design.md` §19.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-veltkamp-subnormal.md`.
