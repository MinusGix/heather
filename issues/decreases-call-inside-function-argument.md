---
title: A recursive call inside a function argument has no equation
status: open
labels: [elaborator,termination]
area: language
created: 2026-12-22
updated: 2026-12-22
---

A `decreases` function can't make its recursive call inside a function that it passes to another one:

    fn fib(n: BitVec(64)) → BitVec(64) decreases BitVec::toNat(n) {
        Form::by_test(BitVec::unsigned_lt_bit(n, BitVec::ofNat(2)), |_| n, |h| BitVec::add(fib(…), fib(…)))
    }

At small widths the equation isn't proved: `recursive call under unsupported binder`. At 64 bits the kernel runs
out of steps. This is with `claude/loop-elaboration-db2c64` at f3d570b9f, whose prover does follow calls into the arms of a
`match`. Any combinator that hands a proof to its branch has this shape.

What works there is to compute the smaller arguments with their proofs first, and `match` on the result:

    match fewer(n) {
        None => n,
        Some(s) => match s { Fewer::mk(a, b, _, _) => BitVec::add(fib(a), fib(b)) }
    }

## Done when

`fib` above has its equation at 64 bits.
