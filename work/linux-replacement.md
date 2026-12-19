---
title: Replace a Linux library routine with a proved Heather version
reviewed: 2026-12-17
milestone: hih-program-logic
---
## Done when
You can link the same C program with either the original object file or Heather’s replacement. A proof about both files tells you why the caller gets the same result and what memory each routine can touch.

## Evidence
Heather can already reason about loops in compiled C, including a string length routine. It can also prove things about the machine code it generates itself.

## Remaining
Join the two proofs for the same function, including how arguments arrive and what the caller gets back. Then try an actual library build with the replacement linked in.

## Resume
Start with a bounded byte search. Pin the original object, replacement bytes and a single System V contract. Compose the lifted return theorem and generated EndToEnd proof. Relink a client and check empty and last-byte cases.

## Handoff
See [[foreign-binary-contracts]], `docs/native/verified-drop-in-equivalence-design.md` and `crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr`. Record build flags, input preconditions, memory frame and callee-saved registers.
