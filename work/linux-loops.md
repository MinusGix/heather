---
title: Recognize the same C loop after the compiler rearranges it
reviewed: 2026-12-23
milestone: [tac-general, hih-program-logic]
---
## Done when
You can give Heather two builds of the same byte search and reuse the proof. If one actually looks for the wrong byte, Heather can show an input where the answers differ.

## Evidence
The old toolchain could read an object file made by a C compiler, follow its jumps and prove several hand-picked loops. That tool is gone. The new model of the processor is much more complete and can decode the same bytes. `lib/native/examples/machine.hthr` has proofs about loops written by hand.

## Remaining
Read an object file again and turn its bytes into something a proof can follow. Then work out what stays true at each trip around the loop across different layouts. Distinguish a wrong answer from a loop Heather simply doesn’t understand yet.

## Resume
Compile a byte search with gcc in two layouts and paste both as lists of bytes. Decode them with `lib/x86`, and prove one with the views of `lib/native/machine`. Count which steps the second needs that the first didn't.

## Handoff
See D4 in `docs/native/verified-drop-in-equivalence-design.md`, [[foreign-binary-contracts]] and [[wp-obligation-tactic]]. The old fixtures are in the tag `legacy-final-2026-12` under `crates/cli/tests/fixtures/lift_obj`, and are good test cases. Keep unsupported instructions and resource limits distinct from disproved claims.
