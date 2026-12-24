---
title: A precondition that calls a function is no longer tested at each call
status: open
labels: [native,export]
area: heather-in-heather
milestone: [nh-library]
created: 2026-12-24
updated: 2026-12-24
---

`heather build --obj` tests the preconditions of an exported function at each call, where they can be
tested. Since the optimizer is in the compiler, a precondition that calls a function with registered
native code isn't tested any more. It is listed under "Assumed about the caller", and the program
goes on with an argument that breaks it.

```
fn even(n: u64) → Bool { n % 2 == 0 }
fn even_native → Native(even) { by read }
register native even_native;
fn halved(n: u64, h: even(n) == true) → u64 { if even(n / 2) { n / 2 } else { n / 2 + 1 } }
```

`halved(9)` from C should stop the program, and it returns. The report is honest about it, so no
theorem is false. But a caller who relied on the test has lost it.

**How to see it.** `scripts/test -p heather-k1-cli --test objects preconditions_are_tested_before_anything_else`
fails on `claude/next` (40ae903e1) with "halved(9) goes on". It passed on master (f3d0e664c).

**Where to look.** `crates/k1-cli/src/build/native.rs` reads from the made guard which preconditions it tests
(`TESTED`), and here the answer for `h` is no. The other preconditions of the test are still tested, and
none of them calls a function.
