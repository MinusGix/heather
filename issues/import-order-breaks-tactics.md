---
title: Importing two files in the other order makes a tactic fail in the library
status: open
labels: [elaborator,tactics,modules]
area: language
created: 2026-12-22
updated: 2026-12-22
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

I don't know the cause. A guess is that some file on the way through `Assumptions` leaves the kernel's
context behind the elaborator's, and that `arithmetic.hthr` is the next one to run a tactic.

`lib/x86/Thread/Programs/Machine.hthr` avoids it by its order of imports, and says so there.
