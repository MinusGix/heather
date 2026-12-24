---
title: Try a different order of optimizations without editing Rust
reviewed: 2026-12-23
milestone: nc-optimizer
---
## Done when
You can swap two optimization passes in Heather and check both versions of the same program. If either version drops a check it still needs, Heather catches it.

## Evidence
The old optimizer is gone. In the new one, a pass is an ordinary Heather function whose result carries its proof, so a wrong pass doesn't check. `examples/compiler-sketch/sketch.hthr` has rules, facts and loops in that style. The real one is being built.

## Remaining
Finish the optimizer's rules, facts and loops. Then try a different order on a loop that can skip a length check only when the caller has already checked the slice.

## Resume
Another session works on the optimizer, so read its branch first. A piece that can be done beside it: in the sketch, swap two passes, compare the code they give for `sum`, and break one on purpose to see what the message says.

## Handoff
See [[bytes-level-passes]], §9 and part C of the [design](../docs/native/compiler-design.md) and `docs/native/optimizer-rules-design.md`. A caller without the length check stays as the example that must be refused.
