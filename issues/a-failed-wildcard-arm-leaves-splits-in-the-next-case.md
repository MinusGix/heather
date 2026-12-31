---
title: A failed wildcard arm leaves splits in the next case
status: closed
labels: [elaboration,match]
area: language
created: 2026-12-30
updated: 2026-12-31
---

While checking the JavaScript TypedArray constructor, a type error under
a wildcard in a dependent match crashed the elaborator. Here is a smaller
example with a misspelling in place of the type error.

```heather
inductive W { A, B, C }
theorem bad(x: W, f: W → Nat): f(x) == f(x) {
    match x {
        A => Refl(),
        _ => match h: f(x) {
            Zero => Refl(),
            Succ(Zero) => Refl(),
            Succ(Succ(y)) => missing,
        },
    }
}
```

After the error for B, the nested split still refers to a local that
no longer exists when checking C. The checker should report the unknown
name in both cases. Replacing `missing` with `Refl()` should check.

## Log

- 2026-12-31: Check each wildcard arm with the elaborator's existing rollback for
  failed attempts. Restoring the local context and the splits together
  lets diagnostics continue in the next case. A resource error still
  escapes immediately, and requests for more information still retry.

  The import-free test now names B and C and accepts the corrected proof.
  All 65 tests in the elaborator's check suite passed. The release compiler
  also reports all seven failing cases of the original TypedArray example
  without a worker panic.
