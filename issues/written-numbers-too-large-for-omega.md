---
title: "`omega` and `ground` can't compare two large written numbers"
status: open
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Proofs about words need such facts all the time, and there is nothing to find out in them:

```heather
theorem a: 5 < 4294967296 { by omega }               // exhausted fuel or structural limit
theorem b: 4096 < 18446744073709551616 { by omega }  // counterexample … [18446744073709551616 = 0]
theorem c: 4096 < 18446744073709551616 { by ground } // can't prove
theorem d: 4096 < 18446744073709551616 { le_of_leb(_, _, Refl()) }
```

Only the last one is proved, at once. `ground` does it up to 2^63, and not from 2^64 - 1 on. `omega` does `3 < 1000`. The answer to `b` is wrong besides:
it takes the number for an unknown and gives it the value 0. Two written numbers could be compared by computing, before anything else is tried. The kernel
does that with `leb`.

It came up in `lib/x86/Thread/Programs/Pass.hthr`, for a buffer of 4096 bytes. See also [[omega-closed-field-value-atomised]].
