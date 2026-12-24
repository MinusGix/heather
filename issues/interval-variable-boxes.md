---
title: Prove inequalities over variable boxes by interval bisection
status: open
labels: [mathematics,tactics,reals]
area: mathematics
created: 2026-10-28
updated: 2026-12-24
---

Enclosures prove a closed comparison such as `exp(1) < 3` by evaluation
(`enclosed_lt_of_search`, `lib/std/float/creal_interval.hthr`; the tactic for it is
[[interval-log-and-reduction]]). A variable can't be enclosed.
CoqInterval and Flyspeck prove inequalities with free variables by
confining each variable to a box and bisecting it.

Sketch (docs/tactics/nonlinear-arithmetic-design.md §8):

- Facts `lo <= x`, `x <= hi` with closed bounds make `x` an interval leaf.
  This requires containment with a variable leaf in `IntervalExpr`/`RealExpr`,
  where the leaf's box is the hypothesis.
- On a miss, split the variable whose interval is widest, up to a box budget.
- The certificate is a tree of `lt_of_search`/`le_of_search` verdicts joined by
  a cover lemma (`lo <= x <= m` or `m <= x <= hi`). At `CReal` the split
  point must be a strict overlap (`x < m + ε` or `m < x`), by cotransitivity,
  because `x <= m ∨ m <= x` does not hold there.

It proves strict goals on bounded boxes, including polynomial bounds that
`nlinarith`'s heuristic does not find (`x³ − x + 1 > 0` on `[-1, 1]`), and
later transcendental ones. It cannot prove tight goals (`0 <= x·x` at
`x = 0`) or use unbounded variables. Those belong to `nlinarith`, so the two
are complementary. The cost is exponential in the number of variables
bisected.

No customer yet. Candidates are the float error bounds and the analysis
layers' sign facts (docs/library/analysis-foundations-design.md §3.5, where Gruntz's
sign facts come from enclosures).

## What it assumes from elsewhere

- **[[dyadic-interval-enclosures]]** (closed) owns the enclosures and the
  verdict lemmas. Assumed here: `lt_of_search`/`le_of_search` and their
  vacuous reading of crossed bounds.

The text before the move to K1: `git show legacy-final-2026-12:issues/interval-variable-boxes.md`.

## Log

- 2026-11-05: gardener: cites a file it shares with [[linarith-simplex-search]] (`docs/tactics/nonlinear-arithmetic-design.md`); [[sos-certificate-oracle]] (`docs/tactics/nonlinear-arithmetic-design.md`).
