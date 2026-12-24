---
title: Call a method on a hypothesis: hf.add(hg)
status: closed
labels: [k1,elaborator,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

With `hf: Deriv(d, f, p)`, `hf.neg()` should find `Deriv::neg`. When `Deriv` is
declared with `fn`, it says `unknown observation or method`, because the type
is unfolded before the name is looked up. It works for a `struct`.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-24: Built: `hf.add(hg)`, `hg.neg` and `hf.scale(c)` find `Deriv::…` by the name of the type as it is written. The value before the dot fills the first parameter that is about `Deriv`. See `docs/language/calls-and-bundles-design.md`.
