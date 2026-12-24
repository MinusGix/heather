---
title: Which Lean fragment translates into a predicative Heather
status: open
labels: [translation,metatheory,design,research]
area: lean-in-heather
milestone: [lean-fragment]
created: 2026-10-20
updated: 2026-12-24
---

Which part of Lean can be translated into Heather, so that Lean proofs can be cited? The goal is a translator over a formal model of Lean. It is not support for Lean's language, and not an import of mathlib (Minus).

The first step is a note that answers, before any code:

1. Lean's `Prop` is impredicative, and its proofs are equal by computation. Heather is predicative and has only `SEq`, `SEmpty` and `Squash` of that kind. Which part of Lean goes over directly? What does the rest need: an axiom that brings a type to a lower universe, a shift of universes, or refusal?
2. Lean's library uses quotients, `Classical.choice` and `propext`. How is each marked, so that a theorem in Heather shows that it rests on them? `heather check --deny-axioms` is what exists. `docs/kernel/axiom-provenance-design.md` has the older plan.
3. Which model of Lean is the translator stated over, and what is trusted?

A template for the third point existed: the rules of the small kernel K0 and a proof that a checker follows them, in Heather without axioms. The rules are here (`lib/c0/k0_spec.hthr`), the proof is gone ([[core-kernel-bootstrap]]). In the other direction, `lean/k1` has K1's rules in Lean.

Other people's work to read first: `docs/surveys/lean-kernels-survey.md` and `docs/surveys/rocq4all-survey.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/lean-translation-fragment.md`.
