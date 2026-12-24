---
title: Do we need more irrelevant types, or more ways out of Squash?
status: open
labels: [kernel,delam,design,sprop]
area: kernel
created: 2026-08-25
updated: 2026-12-24
---

K1 has a few types whose values are all equal by computation: `SEq`, `SEmpty` and `Squash(A)` ("there is an `A`"). Do we need more of this?

1. **Declared types of this kind.** One can't declare an inductive type whose values count as equal. Today it is built from `Squash`, `Unit`, functions and pairs.
2. **Getting out of `Squash`.** `ElimSquash` goes only into another squashed type, and `UnsquashEmpty` turns a squashed contradiction into a real one. There is no way from `Squash(A)` into `SEq`. A decidable `A` can be recovered (`Squash::recover` in `lib/std`).

Don't add a rule because it looks alike. First name a use, the exact type that it needs, and why a squash of an existing type isn't enough. If one step out of `Squash` is all that is missing, one closed rule for it is better than a general notion of "irrelevant type", which would need a third sort. The rules are in `docs/kernel/k1-spec.md`, the reasons in `docs/kernel/sprop-design.md`.

Uses so far:

- Conditions taken as squashed proofs ([[strict-conditions]]) needed the way to `Empty`. It is there.
- [[squashed-termination-evidence]] would need a step from `Squash(A)` to an irrelevant `Acc`. It also needs an equality that K1 doesn't have.

## Done when

A use is recorded that the present rules can't serve, with the smallest rule that would, and Minus has decided. Until then nothing changes in the kernel.

The text before the move to K1: `git show legacy-final-2026-12:issues/sprop-inductives-and-squash-bridges.md`.
