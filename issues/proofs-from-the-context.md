---
title: Theorems that find their arguments and proofs in the context
status: open
labels: [k1,elaborator,design]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

Minus would like theorems to infer the right variables and proofs from what is in
scope. In `lib/std/algebra/field.hthr`, `K.half_pos(hx)` could then be `K.half_pos`,
because `hx: 0 < x` is there.

A parameter could say how to find its proof when a call leaves it out:

```
theorem half_pos({ x: K }, h: 0 < x := by linarith): 0 < half(x)
```

`by linarith` already uses everything in scope, so this also finds proofs that
nobody gave a name.

The previous toolchain had `h: P := infer` and `h: P := omega` for this, and
`docs/proof-guide.md` still describes them. K1 has neither.

To decide:

- Whether a proof that is left out is searched for by default, or only where the
  theorem asks for it.
- What fills in `x` when several hypotheses fit. The goal should come first.
- What the error says when nothing fits.
- What it costs. A search at every call is paid for on every check.

Tracked in `docs/library/surface-plan.md`.
