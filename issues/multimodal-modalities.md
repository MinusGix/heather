---
title: Would guarded recursion (a later modality) fit K1?
status: open
labels: [kernel,delam,metatheory,research]
area: kernel
created: 2026-09-24
updated: 2026-12-24
---

Guarded recursion adds a modality `▷A`, "an `A` one step later". A definition may use itself under `▷`, and a proof by coinduction may use its hypothesis there, with no check of the shape of a program. How would this fit K1?

The older question here was whether `▷` could live beside the code layers of the previous kernel. K1 has no layers and no modality, so that question is gone, and the ground is simpler.

What it could give: corecursive functions and proofs up to transitivity or `bind` without a translation into state machines ([[codata-up-to-friends-round-2]], [[proof-worlds-paco-bisim]]), and guarded interaction trees, which can hold functions as values (`docs/papers/2307.08514.pdf`). It could also give the split between cost and result that [[cost-aware-semantics]] looks at.

What it would cost: a new kind of variable in contexts, new conversion rules in two kernels, and new proofs in `lean/k1`. Lean and Rocq have no counterpart, so [[heather-proof-export]] would refuse it.

Read: Gratzer, Kavvos, Nuyts and Birkedal, *Multimodal Dependent Type Theory* (`docs/papers/2011.15021.pdf`), and Gratzer, *Normalization for Multimodal Type Theory* (`docs/papers/2301.11842.pdf`). They give several modalities from one description, with decidable conversion.

## To answer

1. Can today's `coinductive` with `corec` do what the uses need, with help from the elaborator only? Then nothing is needed in the kernel.
2. If not, is one modality `▷` enough, and what does K1's conversion need for it?

It is research and has no user yet.

The text before the move to K1: `git show legacy-final-2026-12:issues/multimodal-modalities.md`.
