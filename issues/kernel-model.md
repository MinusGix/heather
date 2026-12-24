---
title: Prove the fast kernel's shortcuts against a model of evaluation
status: open
labels: [kernel, semantics, proofs, design, metatheory, lost-in-cutover]
area: heather-in-heather
milestone: [hih-kernel-model]
created: 2026-10-24
updated: 2026-12-24
---

The fast kernel takes shortcuts: it adds, multiplies and compares large numbers at once, works on all bits of a word together, and remembers results. Each has an argument in `docs/kernel/k1-fast-kernel-design.md` and `docs/trust-base.md` and is checked by tests. The need: prove against a model of evaluation that a shortcut gives what the definition gives.

The old library had such a model, `lib/kernel_model`, and all of it is gone (`git show legacy-final-2026-12:lib/kernel_model/reduction.hthr`, `runs.hthr`, `whnf.hthr`). It proved, for the old kernel:

- `Tm::whnf_inst`: evaluating with a variable and then putting in a value gives what evaluating with the value gives, with no more steps. So trying a function on an unknown can't change a verdict.
- `Tm::fold_affine` and `Tm::fold_sync`: a function that adds a constant at each successor, or that walks two numbers together, may be computed at once on `n` successors.
- `Tm::whnf_co`: evaluation as a function that may run forever, with a soundness theorem and no fuel.

## For K1

1. A model of its terms and of one step of evaluation, with declared data types. `lean/k1` has the rules in Lean. `lib/k1` is the start of a version in Heather.
2. The shortcuts for `add`, `sub`, `mul`, `div`, `leb` and `same` on numbers written as a count and a rest. The fast kernel checks the defining equations of a function before it uses a shortcut (`crates/k1-arena/src/fast.rs`). So the theorem is: a function with these equations is this function.
3. The same for words (`words.rs`).

Not in the model: arenas and the tables of remembered results. [[kernel-soundness-review]] looks at those.

## Done when

The theorem of point 2 is proved for one number function and one word function, in Heather or in Lean.

For evaluation that may run forever, `CoTree::rec` and its theorems in `lib/std/codata/coitree/rec.hthr` are a base to start from.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-model.md`.
