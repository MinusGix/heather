---
title: owned fn: a lifted loop cannot carry a &mut word, so io::World is a byte sequence
status: closed
labels: [ownership,loops,io]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-04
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
- 2026-12-03: Narrowed: the world no longer needs it (erased, zero words), and loops are not the obstacle. A `&mut u64` parameter is refused with no loop at all (`owned fn inc(c: &mut u64) { c := c + 1; }`: "the `&mut` parameter `c` is not given back whole and written back"), because the checker gives back only objects (checker.hthr `gives_back`: a written parameter's holder is `KHold`; a plain word is `KPlain`). Supporting a written word needs the checker, its meaning and check_sound to treat a written word parameter as a one-word object (or the reflector to pass it as a one-element sequence). Left open for that.
- 2026-12-04: Fixed in the reflector alone (owned.hthr); the checker already held a written word parameter as an object (`KHold(i, AcWrite)`), licensed `Write(Place(Arg(i), []), v)` and gave it back, so its meaning and check_sound needed nothing new (no axioms). The reflector now (1) writes an `&mut` word parameter's new value into it at the leaf (`reflect_into`: `Write` at no steps, `Ret` the parameter); (2) lends a word to a callee's `&mut` as a copy (an argument read into a plain local first) and rebinds the caller's variable to the callee's written result, with no `Back`/`Death` (`emit_call`); (3) binds a `Loop::steps` pass's `let`s once (`peel_lets`) before reading its next state, so `inc(&mut c)` in a loop over words is reflected once. Covered: `inc(c: &mut u64)`, writes beside a result, a read-only `&mut`, helpers lent an `&mut` parameter or a local, a buffer and a word side by side, a `&mut` word as `while` state, a helper writing it each pass of a `for`, and a cursor a scanner moves (owned_word_state_tests.hthr §3; native: kernels.hthr `first_word_at`, `tally`). Left: compile-owned prints an `&mut u64` entry parameter's signature as `u64` (crates/cli/src/owned.rs).
