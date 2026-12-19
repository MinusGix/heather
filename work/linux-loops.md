---
title: Recognize the same C loop after the compiler rearranges it
reviewed: 2026-12-17
milestone: [tac-general, hih-pl-wp]
---
## Done when
You can give Heather two builds of the same byte search and reuse the proof. If one actually looks for the wrong byte, Heather can show an input where the answers differ.

## Evidence
Heather can follow jumps and prove several hand-picked loops. A string scan that stops at a newline instead of a zero already fails the check, but you don’t get a string that demonstrates the bug.

## Remaining
Work out what stays true at each trip around the loop across different layouts. Distinguish a wrong answer from a loop Heather simply doesn’t understand yet.

## Resume
Compare two layouts in `crates/cli/tests/fixtures/lift_obj/`. Infer a candidate invariant from the cursor and bound, check it with the existing walk tactic, then replay a concrete witness on the mutated scan.

## Handoff
See D4 and the audit-obj explorer in `docs/native/verified-drop-in-equivalence-design.md` and [[wp-obligation-tactic]]. Keep unsupported instructions and resource limits distinct from disproved claims.
