---
title: Make ownership predictable in ordinary runtime functions
reviewed: 2026-12-17
milestone: [nh-ownership, nh-front]
---
## Done when
You can lend a runtime function part of a buffer to update in place. If the function might overwrite data another caller is still reading, Heather explains the conflict. It never silently copies the buffer to make the problem go away.

## Evidence
Owned functions already have explicit moves and checked borrows. They share a backend with ordinary runtime functions, but you still have to choose which kind of function to write.

## Remaining
Try the same buffer update both ways. Find out where the rules differ, especially when a record holds on to a reference after a call. Work out what existing programs would need to change.

## Resume
Start from a borrowed update in `examples/owned-native/borrowed.hthr`. Compare acceptance and generated memory traffic against the runtime frontend. Try disjoint slices, then overlapping slices and a stored view. Document any migration before changing defaults.

## Handoff
See [[ownership-discipline-over-code]], the 2026-11-24 entry in `docs/roadmap.md`, `docs/language/ownership-design.md` and `lib/lang/ownership/checker.hthr`. Keep the check in the library. Shared lowering alone says nothing about which loans the frontend accepts.
