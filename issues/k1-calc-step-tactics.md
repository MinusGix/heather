---
title: Accept a tactic as a calc step
status: open
labels: [k1,tactics,ergonomics]
area: tactics
milestone: [none]
created: 2026-12-21
updated: 2026-12-21
---

On K1, `calc { a = b := by ring, }` fails with "tactic needs an expected
type", although the step states its endpoints. Each step has to be a `have`
first. Pass the step's equation as the expected type.

Second, a `calc` over products failed with "calc exhausted its rewrite or
kernel budget", where a generic transitivity lemma over the same three
equations checked at once. The steps were the ones in `next` in
`examples/first-steps/sums.hthr`.
