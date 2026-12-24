---
title: The checker in Lean doesn't finish 4% of std
status: open
labels: [kernel,soundness,perf]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The [checker in Lean](../lean/k1/README.md#a-checker-that-runs) is the only one with a proof that what it accepts follows the
rules. With 100,000 steps for each declaration it accepts 18,604 of the 19,378 in `std` and refuses none. 774 don't
finish, and 1,447 more use one of those. I tried 408 of the 774 again with 1,000,000 steps: 234 were
accepted and 174 still didn't finish. `x86` and `native` haven't been tried.

**What is slow:**

- **Equalities between large structures.** `op(op(C))` and `C` have the same data (`op_op` in `lib/std/category/category.hthr`), with a proof
  that is just `Refl()`. After 5 million steps there is no answer. The checker compares the types of the fields under
  their binders, and meets `C.hom(a, b)` again for each pair of variables and each depth. The memo has the
  context in its key, so it doesn't see that these are the same question. The same goes for
  functors, adjunctions and monads.
- **Computing with bytes and words.** `says_missing` in `lib/std/world/error.hthr` works out the text of an error message. It ran
  out of 5 GB. Here the fast kernel has packed words and shortcuts for arithmetic. This checker has neither, on purpose.
- **Typing each term on the way again.** Most steps go there. It would not be needed with a proof that computation keeps types,
  and nobody has one for these rules (the reason is under Step 1 in
  [the plan](../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent)).

**Ideas, not tried:** leave the variables that a term doesn't use out of the key of the memo. That needs a proof that a derivation can be moved
to a larger context. For words, the checker could prove an equation once and use it, as a
Heather proof does.

To see two that don't finish, from the root of the repository:

```sh
heather-k1 check lib/std/category/category.hthr --root lib --wire-out category.k1
(cd lean/k1 && lake build check) && lean/k1/.lake/build/bin/check category.k1 100000
```
