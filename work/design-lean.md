---
title: Design a way to bring Lean proofs into Heather
reviewed: 2026-12-23
milestone: lean-fragment
---
## Done when
You can look at a small Lean theorem and tell whether its proof would carry over to Heather. A worked example shows where a Lean assumption would change the meaning.

## Evidence
We can already run a checker for Heather proofs in Lean, and `lean/k1` has the rules of Heather's new kernel. Going the other way raises questions about Lean treating all proofs of the same proposition as equal. Heather's new kernel has a type of that kind too, which narrows the gap.

## Remaining
Translate a small list proof by hand. Then try one that depends on a rule Heather doesn’t share and explain whether to reject it or ask for a different statement.

## Resume
Use [[lean-translation-fragment]] to write the fragment design. Trace universes, impredicative Prop, proof irrelevance and elimination into data. Include one source and target statement side by side.

## Handoff
Keep Lean-to-Heather import separate from exporting a Heather theorem to Lean. This proposal ends with a design and examples.
