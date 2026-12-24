---
title: Importing two files in the other order makes a tactic fail in the library
status: closed
labels: [elaborator,tactics,modules]
area: language
created: 2026-12-22
updated: 2026-12-24
---

Two files with the same two imports, in another order. This one checks:

    import x86::Thread::Placed;
    import x86::Thread::Assumptions;

This one doesn't:

    import x86::Thread::Assumptions;
    import x86::Thread::Placed;

    lib/std/tactic/arith/arithmetic.hthr:199:46: error: tactic needs a synchronized kernel context
    theorem addMulZero(i: Nat): i * 0 + 0 == 0 = ring();

The message comes from `crates/elab-v2-arena/src/tactics.rs:49`. It names a line in the library that
is fine, and that both files reach. So the order in which files are elaborated decides whether
`ring` works there.

## Cause

Tactics work on a copy of everything that was checked, in the small kernel. Definitions are copied
as they are, and types were checked again there. That kernel shares nothing between equal terms, so
`Machine::Step`, the relation of all steps of the x86 machine, took more than its budget. Making the
copy failed, the reason was dropped, and every later tactic of the run reported the wrong thing. The
order of the imports decided only whether `Machine::Step` came first.

## Fix

A type that takes too long is now entered into the copy with its names and their types, as theorems
are. A tactic can still speak about it, and can't compute with it. The finished declaration is
checked as before. The test is `a_type_too_large_for_the_copy_stops_no_tactic` in
`crates/elab-v2-arena/tests/tactics.rs`.

The budget is still spent once for each run that needs such a copy, about half a second. Checking
these types there faster would take sharing in `crates/k1`.
