---
title: Check a small neural network’s answers and gradients
reviewed: 2026-12-23
milestone: [ml-layers, ml-float-forward]
needs: [math-matrices]
---
## Done when
For one small network, you can prove the backwards pass gives the derivative and see how far the floating-point prediction can be from the exact answer.

## Evidence
The roadmap has a design for layers and a survey of the maths behind them. Heather has rounding proofs for individual operations in `lib/std/float`, and derivatives in `lib/std/analysis/calculus`. Nothing about networks is written.

## Remaining
Build a tiny network with a linear layer and a squaring step. Use the same description for exact and rounded predictions. Keep the error bound on the prediction separate from the proof about the derivative.

## Resume
Run a two-input model over rationals, then floats. Reuse the matrix transpose law for the reverse pass. Check a concrete gradient by expanding the polynomial and compare it to the general rule.

## Handoff
See [[ml-tensor-shapes]], [[ml-layers-reverse-mode]], [[ml-scalar-refinement]] and `docs/surveys/wick-survey.md`. State the input range needed to avoid overflow.
