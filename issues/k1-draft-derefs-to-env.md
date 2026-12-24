---
title: A Draft can be cloned as an ordinary Env
status: open
labels: [kernel]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

A `Draft` (`crates/k1/src/lib.rs`) is an environment for tactics. `Draft::assume`
adds a declaration without checking it, so nothing that a `Draft` accepts counts as
checked. But it derefs to `Env`, which is `Clone`, so `(*draft).clone()` is an
ordinary `Env` that contains unchecked declarations.

Nothing does this today (searched on 2026-12-23), and `heather replay` never uses a
`Draft`. The type could still rule it out. For example, `Draft` could offer the few
methods that tactics use, or a view that can't be cloned.

Found by the [kernel review](../docs/kernel/k1-review-2026-12.md).
