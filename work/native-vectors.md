---
title: Let a native program grow a vector safely
reviewed: 2026-12-17
milestone: [nh-heap, nh-ownership]
---
## Done when
A program can start with room for two items, push enough to grow twice and read every item back. If it runs out of room, it gets an error and can still read what it saved.

## Evidence
A demo already doubles the space for a vector and copies the live values into the new space.

## Remaining
Give callers a way to reserve space, append and read. Prove what happens to the old values on both success and failure.

## Resume
Exercise reserve, push and read from a second caller with a deliberately small arena. Compare the observations with a list after each growth and a failed allocation.

## Handoff
See G in `docs/native/priorities.md`, `lib/native/data/poly_arena_containers_native.hthr` and `lib/_tests/native/poly_arena_containers_tests.hthr`. Bring the same operations back to the growable map.
