---
title: Use the ownership algebra in the compiler's ownership check
status: open
labels: [algebra,native,ownership]
area: mathematics
milestone: [nc-ownership]
created: 2026-11-09
updated: 2026-12-23
---

Code that owns a piece of memory alone may change it without anyone noticing.
A proof about such code wants to pass ownership on, split it when something is
lent, and put it together again when the loan ends.

The algebra for that is in the library and checks today:

- `lib/std/algebra/pcm.hthr`: the class `Pcm`, `Exclusive`, `Update`, the
  separating conjunction `Sep` and its frame theorem.
- `lib/std/algebra/pcm_share.hthr`: shares as rational numbers of at most one.
  A share of a loan can be split again and again, which counting can't do.
- `lib/std/sys/machine/footprint_frame.hthr` and `access_frame.hthr`: ownership
  of addresses and of paths into a value.

Nothing uses it yet. The old compiler's ownership rules, and its arena that
handed out memory which the caller owned, are gone.

## What is needed

The ownership part of the new compiler (`docs/native/compiler-design.md` §13,
part E) should say "this function alone holds `xs`" with this algebra, or say
why it doesn't. One small library of facts about "apart" should serve the
checker, the optimizer and the final proof.

## Done when

The theorem that the ownership check is right states uniqueness through `Pcm`,
and an allocation gives its caller memory that it owns alone.

Reasons for the design: `docs/library/separation-algebra-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/separation-algebra-ownership.md`.
