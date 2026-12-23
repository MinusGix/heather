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

**Built 2026-12-23:** [leaving out proofs that are in scope](../docs/language/proofs-from-scope-design.md).
It looks through the scope wherever a proof is left out, and `h: P := by omega` runs at
the call. It finds 406 of 420 hypotheses that the library passes by name, where matching
finds about 35.

- [x] Look in scope for proofs that are left out, with the messages.
- [x] `h: P := by omega` runs at each call that leaves it out.
- [x] `derivative.hthr` written this way, to read and judge.
- [ ] Decide whether the rest of the library is written this way.

Tracked in `docs/library/surface-plan.md`.
