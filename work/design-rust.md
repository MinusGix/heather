---
title: Design a way to check Rust code in Heather
reviewed: 2026-12-17
milestone: rust-design
---
## Done when
For a short Rust function that updates a borrowed slice, we can say what Heather would check, which Rust rules it would rely on and which programs it would turn away.

## Evidence
Heather already checks ownership in its own programs and can call them from Rust. Reading somebody else’s Rust code poses a different question about what the original program means.

## Remaining
Work through an update that succeeds and an out-of-bounds one. Decide whether to translate the source or the simpler form Rust uses after type checking.

## Resume
Compare surface Rust and MIR for the same example. Specify reborrows, bounds checks, overflow and panic behavior. Show how the chosen semantics relates to the Heather memory model.

## Handoff
See [[rust-translation-design]] and `docs/language/ownership-design.md`. The deliverable is a design and worked translation with an explicit unsupported case.
