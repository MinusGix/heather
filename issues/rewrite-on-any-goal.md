---
title: rw in a goal that is not an equation, and along ≈
status: closed
labels: [k1,tactics]
area: tactics
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

`by rw(h)` proves an equation. In a goal such as `P(b)` or `b <= c` the proof
falls back to `J` with a written motive, or to a `respects` lemma with all its
arguments.

- [x] `rw(h); p` changes `P(a)` to `P(b)` for any `P`, and `rw(h) in q;` a hypothesis.
- [x] With `h: a ≈ b`, `rw` uses the lemmas that say an operation respects `≈`. They are added
  with `register rw name;`.

What it can't do is in `docs/language/working-on-goals-design.md`, under Known limits.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-24: Closed: done. Built in December 2026: any goal, hypotheses and ≈. What still fails is in rewrite-every-instance. docs/language/working-on-goals-design.md, section 3; crates/k1-cli/tests/goals.rs
