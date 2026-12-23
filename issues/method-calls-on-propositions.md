---
title: Call a method on a hypothesis: hf.add(hg)
status: open
labels: [k1,elaborator,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

With `hf: Deriv(d, f, p)`, `hf.neg()` should find `Deriv::neg`. When `Deriv` is
declared with `fn`, it says `unknown observation or method`, because the type
is unfolded before the name is looked up. It works for a `struct`.

Tracked in `docs/library/surface-plan.md`.
