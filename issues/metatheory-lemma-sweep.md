---
title: Which lemmas about K1's rules are proved, tested or neither
status: open
labels: [kernel,delam,metatheory,testing]
area: kernel
created: 2026-07-25
updated: 2026-12-24
code: crates/kernel/tests/ch05_06_lemmas.rs:1 @ HEAD
---

Which facts about K1's rules are proved, which are only tested, and which are neither? Keep one list and close its gaps.

**Proved in Lean** (`lean/k1`, `docs/kernel/k1-metatheory.md`): the core rules can't prove `False` in the lowest universes. The same holds for all universes when there are no earlier definitions. A checker written in Lean follows the core rules.

**Not proved:**

- The two consistency results together: all universes, with earlier definitions.
- Consistency with declared data types and coinductive types.
- Anything about the two Rust kernels (`docs/trust-base.md`, "Known gaps"). They are tested against each other and against K0.
- Completeness: [[kernel-conversion-completeness]].

## How to look for gaps

Half of a lemma is a blind spot of the shape of its other half. The old suite tested that computation keeps the type of a *term*. Nobody tested that a *type* stays a type at its level when it computes, and one rule broke that for three phases of work while a test met the case hundreds of times in every run. So for each rule write down the lemmas it should satisfy, and check that both halves have a proof or a test:

- substitution and weakening keep typing, for terms and for universe levels
- computation keeps typing, for terms and for types
- an inferred type is well formed
- one step and the evaluator agree on what is finished
- levels that are equal as numbers are equal everywhere, also under a stuck term. The old kernel compared `max(a, b)` with `max(b, a)` as text in one place.

Random terms found less than expected, because the generator rarely made the case that matters. Count which rules a run reaches. The branch `claude/nice-einstein-bw01bs` has this for K1 (`scripts/kernel-coverage`, `scripts/kernel-mutants`).

The old audit is `docs/kernel/ch05-06-lemma-audit.md`, its tests `git show legacy-final-2026-12:crates/kernel/tests/ch05_06_lemmas.rs`.

## Done when

`docs/kernel/k1-metatheory.md` has a table of rule, lemma, and proof or test, and no row is empty without saying why.

The text before the move to K1: `git show legacy-final-2026-12:issues/metatheory-lemma-sweep.md`.
