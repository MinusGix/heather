---
title: Accept a tactic as a calc step
status: closed
labels: [k1,tactics,ergonomics]
area: tactics
milestone: [none]
created: 2026-12-21
updated: 2026-12-22
---

On K1, `calc { a = b := by ring, }` fails with "tactic needs an expected
type", although the step states its endpoints. Each step has to be a `have`
first. Pass the step's equation as the expected type.

Second, a `calc` over products failed with "calc exhausted its rewrite or
kernel budget", where a generic transitivity lemma over the same three
equations checked at once. The steps were the ones in `next` in
`examples/first-steps/sums.hthr`.

## Log

**2026-12-22** — Minus asked for a powerful `calc`: any tactic as a step, any
relation with a transitivity law, and chains that mix `=`, `≈`, `<=` and `<`.
The library before K1 used `calc` about 460 times and now uses it once. Tracked
in `docs/library/surface-plan.md`.

**2026-12-22** — Done, see `docs/tactics/calc-design.md`. A step is an ordinary
statement with any proof. `Trans` instances join steps, for Nat, Int, Rat, the
reals and every ordered structure. The budget error came from checking each
step's proof up to four times within one budget. Each proof is now checked once
against its statement. Steps without a proof are refused, a step under a
function is `:= by rw(h)`, and the goal is compared by ordinary conversion. Not
part of it: `ring` still refuses `triangle(k)` as an unknown
([[k1-ring-opaque-atoms]]), and `by rw` doesn't work along `≈`
([[rewrite-on-any-goal]]). Found on the way: [[plus-before-first-decreases]].
