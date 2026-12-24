---
title: Make ownership predictable in ordinary functions
reviewed: 2026-12-23
milestone: nc-ownership
---
## Done when
You can lend a function part of a buffer to update in place. If the function might overwrite data another caller is still reading, Heather explains the conflict. It never silently copies the buffer to make the problem go away.

## Evidence
- There is one kind of function now. `&mut` lends a value in ordinary code, and proofs see an ordinary function.
- The new compiler reads writes to lent buffers. `reverse`, `rotate` and similar examples become machine code that changes memory in place.
- Nothing checks yet that a caller doesn't use the old value again. The checker of the old `owned fn`, with its proof, is gone.

## Remaining
Port the rules, the local invariant and the list of bugs from the old checker. Decide how a second use is explained, and what happens when a record holds on to a reference after a call.

## Resume
Write three callers of `reverse` from `lib/native/examples`: one that forgets the old list, one that reads it afterwards, and one that lends two parts of a buffer. Say what each should be told. An ownership design is in progress in another session, so look for its branch before writing rules.

## Handoff
See [[ownership-discipline-over-code]], §13 of the [compiler's design](../docs/native/compiler-design.md) and `docs/language/ownership-design.md`, which has the soundness proof and its bugs. `examples/compiler-sketch/in_place.hthr` proves the step for straight-line code. The old checker is `git show legacy-final-2026-12:lib/lang/ownership/checker.hthr`.
