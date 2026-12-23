---
title: Replace a Linux library routine with a proved Heather version
reviewed: 2026-12-23
milestone: hih-program-logic
---
## Done when
You can link the same C program with either the original object file or Heather’s replacement. A proof about both files tells you why the caller gets the same result and what memory each routine can touch.

## Evidence
The old toolchain could reason about loops in compiled C, including a string length routine. That is gone. What exists is one half: the new compiler proves what its own bytes do when C calls them, for instance for `memchr` and `memcpy`.

## Remaining
The other half: a theorem about the C compiler's bytes, on the same model of the processor and with the same statement about arguments and results. Then try an actual library build with the replacement linked in, which needs object files.

## Resume
Take `memchr` from `lib/native/examples/buffers.hthr` and the bytes gcc makes for the same loop. State both theorems with the statement in `lib/native/machine/called.hthr`, and prove that they give equal answers. Check empty and last-byte cases.

## Handoff
See [[foreign-binary-contracts]] and `docs/native/verified-drop-in-equivalence-design.md`. The model is `lib/x86`. The old proof about `strlen` is `git show legacy-final-2026-12:crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr`. Record build flags, conditions on the input, the memory it may touch and the registers it must keep.
