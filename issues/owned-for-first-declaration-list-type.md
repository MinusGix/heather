---
title: A fresh check fails when a module's first declaration is an owned fn with a for loop
status: closed
labels: [elab,ownership,regression]
area: heather-in-heather
created: 2026-12-19
updated: 2026-12-24
---

On master fc19428, checking a module afresh (no cached image) fails when its first declaration is an `owned fn` containing a `for` loop:

    the type of this `for`'s list could not be recovered

The error comes from the loop lifter (crates/elab/src/loops.rs, near the `infer` at ~L405 and the error at ~L953). Its type oracle (`infer_local`, crates/elab/src/measure_context.rs) cannot resolve `List` at that point.

It disappears when an earlier declaration in the same module mentions `List`, for example `fn shim(x: List<u8>) → List<u64> { [] }`. A declaration that only returns `Nat` does not help. A fresh check of the existing lib/_tests owned_loop_return_tests.hthr fails the same way. Warm checks and the `--fast`/`--pr` lanes replay cached images, so they do not see it.

Seen while verifying lib/std/text/regex/native.hthr and matcher.hthr (issues/regex-matcher-dead-state-stop.md). Both were checked with a temporary shim, not committed. Suspected commits, not bisected: a3f258a, 33a50de, cc9d424, d0bee34, 28b45de.

## Done when

A module whose first declaration is an `owned fn` with a `for` checks from a cold cache with no shim, and a test pins it (a lib/_tests module that begins with such a function, checked without stale images).

## Log

- 2026-12-24: Closed: done. A module may start with a function that has a for. crates/k1-cli/tests/loops.hthr; tried a file whose first function is `for x in xs { t := t + x; }`
