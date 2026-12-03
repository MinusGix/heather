---
title: owned fn: a loop over three guarded sequences takes nine words (axpy refused at the plan)
status: closed
labels: [ownership,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`examples/owned-native/kernels.hthr`'s `axpy` (`dst`, `xs`, `ys`, `a`, `n`:
eight words) loops `for i in 0..n` over three guarded element reads and a
guarded write. Its lifted loop takes the function's eight words and its
counter, nine, and the bytes level passes at most eight (six System V
argument registers, two on the stack), so `compile-owned` refuses it at
the plan.

It compiled before the reads were guarded
(issues/owned-nth-unwrap-or-unchecked-read.md): the loop routine dropped
the three length words it only carried round
(`lib/lang/ownership/placement_trim.hthr`), leaving six. A guard reads
each length, so none can be dropped now. The same holds for
`lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr`'s `axpy`
(`axpy_widths = [8, 9]`, `axpy_lowers = False`).

Ways out, any of which makes the kernel compile again:

- pass words past the eighth on the stack, or spill a routine's entry
  words to its frame (the unified framed-spilling work on the bytes level);
- give an `owned fn` precondition parameters (`h: n <= xs.len()`) and its
  lifted loop the range's test as a fact, so the reads are the proven
  `xs.at(i)` and the lengths are dead again;
- hoist a loop-invariant length out of the loop's words (read once at
  entry, the bound folded into one `min`).

## Done when

`compile-owned examples/owned-native/kernels.hthr axpy` compiles and runs
its loop with every read in bounds, `crates/cli/tests/native_owned.rs`
moves `axpy` from the refusals back to the buffer and C-link cases, and
`owned_multifn_tuples_tests.hthr`'s `axpy_lowers` holds.

## Log

- 2026-12-03: Closed by inlining (the inline-loops branch, merged with this): a loop function is placed at its call as a bytes_level::Loop in its caller's routine (Callee::Inline), so it passes no words and the guards read the lengths there. axpy compiles certified (zeros:3 1,2,3 10,20,30 5 3 gives 15,30,45; n past the lists' end stops at it); owned_multifn_tuples_tests' axpy_widths = [8, 0], axpy_lowers = True; native_owned has axpy back in the buffer and C-link cases.
