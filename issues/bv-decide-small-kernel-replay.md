---
title: The small kernel can't finish a bv_decide certificate
status: open
labels: [tactics,bitvec,kernel,trust]
area: tactics
created: 2026-12-22
updated: 2026-12-24
---

`heather replay` with the small kernel accepts every theorem in `lib/std/tactic/bv/`, but
stops at its nesting limit on a certificate, even for a goal about two bits. A certificate
is evaluated on packed words. The small kernel has none, so it takes each word apart bit
by bit.

The result is that proofs by `bv_decide` rest on the fast kernel alone
(`docs/trust-base.md`).

Ideas:

- A second evaluator for certificates only. It would read the certificate from the saved
  term and follow it as `run` does. It wouldn't check that this is what the term means.
- Smaller sets: number the variables again for each step.
- A checker that keeps clauses as short lists of numbers, for small goals only.

Parent: [[lrat-certified-bitvector-decision]].

Which declarations are given up today isn't written down: [[small-kernel-names-what-it-skips]].
