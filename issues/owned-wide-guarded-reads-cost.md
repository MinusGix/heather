---
title: The proof that a function compiled runs out of steps at about 15 tests
status: open
labels: [ownership,native,perf]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-12-03
updated: 2026-12-24
---

`by read` makes code for a function, and one line proves that the machine code passed the
compiler's own tests. For a function of ordinary size that line fails:

```heather
fn f(xs: List<u8>, n: u64, h: n.toNat() <= len(xs)) → u64 {
    if n < 16 { 0 }
    else if xs[0] == 60 { 0 } else if xs[1] == 61 { 1 } …      // 16 such tests
    else { 99 }
}
fn f::native → Native(f) { by read }
theorem f_compiles: (Native::compile_native(f::native)).ok = true { Refl() }
```

```text
error: the kernel ran out of steps before it could decide this declaration.
```

With 12 tests it checks in about 4 seconds. With 16 it doesn't. `lower_bound` and
`divided_often` in the examples have the same problem
([machine.hthr](../lib/native/examples/machine.hthr) says so). A scanner that looks for a few keywords is already too large.

## What should happen

- The cost grows in proportion to the code, and a function with a hundred tests and reads compiles.
  `docs/native/compiler-design.md` §7 has measured that for the reader. The same table is needed for the
  machine stage: tests in a row, reads in a row, values that live at the same time.
- Find what grows faster (`scripts/perf why`). A limit that is raised only moves the problem.
- Better still, the line goes away: a theorem says that a plan with a slot for each value always
  passes (§10, "How a plan can never fail").

## Done when

The function above checks with 100 tests, in time proportional to their number.

## From before

In the old toolchain 16 reads in a row took nine minutes to plan, and its insertion sort six and a half.

The text before the move to K1: `git show legacy-final-2026-12:issues/owned-wide-guarded-reads-cost.md`.
