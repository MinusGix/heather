---
title: while decreases: a measure assigned inside if arms is opaque to the obligation
status: closed
labels: [elaboration,termination,loops]
area: language
created: 2026-12-03
updated: 2026-12-24
---

A `while … decreases m` whose body assigns the measured word inside the
arms of an `if` gets an obligation where the word after the pass is an
opaque local (`left__3`), bound by taking the joined state apart, so
`omega` cannot see that every arm decreases it:

    while 0 < left decreases left.toNat() {
        let k: u64 = io::read(&mut w, 0, &mut buf, n);
        if k.eq_bit(0) { left := 0; } else { … left := left - 1; … }
    }

Even `left := if stop { 0 } else { left - 1 };` after the branches fails
the same way. Before `io::World` was `linux_world`'s `Io`, filters of
this shape checked only because `io::read`'s pure reading always
answered 0, so every arm the obligation could reach set `left := 0`.

Workaround (examples/owned-native/filters.hthr): count the measure down
first, outside every branch, and stop with a second word in the test
(`while stop < left { left := left - 1; … stop := MAX; … }`).

Wanted: the obligation keeps each arm's assignment (the join's outputs as
the arms' terms, or one obligation per arm).

## Log

- 2026-12-24: Closed: done. A while whose measure is assigned in both arms of an if is accepted. crates/k1-cli/tests/loops.hthr; tried with `while 0 < left { if t == 5 { left := 0; } else { left := left - 1; } }`
