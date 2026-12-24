---
title: State that an exported proof checks
status: open
labels: [translation,metatheory,design]
area: heather-in-lean-coq
milestone: [export-fragment]
created: 2026-10-20
updated: 2026-12-24
---

State the theorem "what Heather's kernel accepts and the exporter translates is accepted by the target", at first on paper. [[heather-proof-export]] owns the exporter.

With an intermediate language between the two, it splits into three parts:

1. Translating from K1 keeps typing and conversion. This is the only part about Heather, so state it first. Each conversion rule of `docs/kernel/k1-spec.md` needs a rule on the other side: computation of functions, matches and `Corec`, η for functions and structs, and irrelevance of `SEq`, `SEmpty` and `Squash`.
2. The intermediate language embeds into Rocq's theory (MetaCoq). This holds for less, since Rocq has no η for the unit type. The statement should name that smaller fragment.
3. It embeds into a model of Lean's kernel (Lean4Lean).

The shortcuts of the fast kernel (`docs/kernel/k1-fast-kernel-design.md` §4) stay outside, because they decide the same relation.

`lean/k1` has the rules of K1 as definitions in Lean, so the first part can be stated there. The older plan is `docs/library/export-fragment-design.md` §8.

Not started. It waits until an exporter shows which rules a real library needs.

The text before the move to K1: `git show legacy-final-2026-12:issues/export-checks-theorem.md`.
