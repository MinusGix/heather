---
title: owned fn: a lifted loop cannot carry a &mut word, so io::World is a byte sequence
status: open
labels: [ownership,loops,io]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

The `io::World` capability an `owned fn` threads through its I/O calls is
`List<u8>` (an empty buffer at run time, `--arg zeros:0`), not a word,
because a lifted loop cannot carry a `&mut` word as state: a `while` whose
body calls `io::read(&mut w, …)` with `w: &mut u64` is refused by the
reflector ("`w` is passed twice"). So every I/O program spends two words
(pointer and length) on a capability with no content, which matters
against the bytes level's eight-word limit for a loop
([[owned-lifted-loop-words-past-eight]]).

Wanted: a lifted loop takes a `&mut` word as a written parameter (state
word in, written back), and `io::World` becomes a zero- or one-word
capability. Related: [[owned-io-level2-world]].

## Log

- 2026-12-03: 2026-12-03: Moot for the world: `io::World` is `linux_world`'s `Io` and is erased from the published program (owned.hthr's `erase_world`), so it takes no words at all, and loops are inlined into their callers (no eight-word loop wall). A lifted loop still cannot carry a `&mut` *word* as state in general; see the reflector work in this round.
