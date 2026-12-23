---
title: rw in a goal that is not an equation, and along ≈
status: open
labels: [k1,tactics]
area: tactics
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`by rw(h)` proves an equation. In a goal such as `P(b)` or `b <= c` the proof
falls back to `J` with a written motive, or to a `respects` lemma with all its
arguments.

- [ ] `rw(h); p` changes `P(a)` to `P(b)` for any `P`.
- [ ] With `h: a ≈ b`, `rw` uses the lemmas that say an operation respects `≈`.

Tracked in `docs/library/surface-plan.md`.
