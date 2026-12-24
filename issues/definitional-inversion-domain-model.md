---
title: Injective type formers and subject reduction in Heather, by a model of finite data
status: open
labels: [metatheory, research, design, lost-in-cutover]
area: mathematics
milestone: [math-metatheory]
created: 2026-10-25
updated: 2026-12-24
---

If two function types are equal by the kernel's rules, their parts are equal. If two sorts are equal, their levels are. A type stays the type of a term after a step of computation. These facts are needed for any proof that a checker is right, and the usual way to them is normalisation, which Heather can't prove about itself.

There is another way (Carneiro, Coquand and others, arXiv:2607.13662): a model made of finite data, and a relation defined by recursion on that data. It needs only induction on numbers, so Heather can do it for a theory as strong as its own. The argument is in `docs/surveys/definitional-inversion-survey.md`.

The previous library had it finished for the small kernel K0, and it is gone. The files were `lib/c0/k0_domain_*` (the model), `k0_lr_*` (the relation), `k0_fund_*` (every rule respects it, of which only `k0_fund_main` is here), and `k0_regularity`, `k0_red_sound` and `k0_sort_valid` (what follows). See `git show legacy-final-2026-12:lib/c0/k0_regularity.hthr`, and `docs/kernel/k0-metatheory.md` for the account.

## Wanted

1. Bring these files back for K0. They are ordinary Heather proofs about lists and numbers, without machine code. The syntax and rules that they stand on are still in `lib/c0`.
2. Extend them to K1's rules (`docs/kernel/k1-spec.md`): functions, pairs and unit with η, `Id`, universes, the irrelevant types.
3. Data types and `Corec` last. The paper has nothing on declared data types.

It gives no normalisation, no decidable conversion and no consistency.

`lean/k1` proves other facts about K1 in Lean ([[metatheory-lemma-sweep]]). Do 1 only if these proofs are to live in Heather.

## Done when

Injectivity of function types, and that a step of computation keeps the type, are theorems in `lib/` again for K0.

The plan for the move (`docs/kernel/k1-cutover-plan.md`, Tier 3) wants K1 checked in K1 "instead of carrying legacy DeLaM/W-type
proofs". So whether this model comes back, or the effort goes into K1's own rules, is a question to Minus. It was 23 files with
1,773 theorems.

The text before the move to K1: `git show legacy-final-2026-12:issues/definitional-inversion-domain-model.md`.
