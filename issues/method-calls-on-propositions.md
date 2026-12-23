---
title: Call a method on a hypothesis: hf.add(hg)
status: open
labels: [k1,elaborator,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-23
---

With `hf: Deriv(d, f, p)`, `hf.neg()` should find `Deriv::neg`. When `Deriv` is
declared with `fn`, it says `unknown observation or method`, because the type
is unfolded before the name is looked up. It works for a `struct`.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-23: Designed in `docs/language/calls-and-bundles-design.md` §1, with a
  prototype on the branch `claude/design-calls`. The name is looked up as it is
  written, and then unfolded a step at a time. Decisions 1 to 3 there are open.
