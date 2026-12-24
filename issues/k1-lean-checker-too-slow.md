---
title: The checker in Lean doesn't finish 54 proofs of std
status: open
labels: [kernel,soundness,perf]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The [checker in Lean](../lean/k1/README.md#a-checker-that-runs) is the only one with a proof that what it accepts follows the
rules. With 100,000 steps for each declaration it accepts 20,404 of the 20,498 in `std` (at `622ac901a`) and refuses none. With 1,000,000 steps for the other
94, it accepts 40 more. 54 are left. `x86` and `native` haven't been tried.

**The small Rust kernel doesn't finish these 54 either** when it replays `std` with 20 million steps for each. (With every definition opened it finishes one,
`says_missing`.) Only the fast kernel has checked them. They are grouped by what they use, and I didn't look at the work of each:

| Cause | Number | Which |
| --- | ---: | --- |
| Ciphers, and facts about all 256 bytes | 26 | `crypto`: 15 of AES, 11 of GCM and GHASH |
| Worked examples with sets, maps and graphs | 17 | 12 in `graph::examples`, 3 in `memory::examples`, 2 in `memory::heap::examples` |
| Certificates of `by bv_decide` | 9 | 5 of the tests in `tactic::bv::tests`, 4 in `text::utf8` (such as `read_write`) |
| Texts | 2 | `says_missing` and `says_another` in `world::error` |

Seven of them run out of 6 GB of memory, not of steps.

**Typing each term on the way again** is most of the work everywhere. It would not be needed with a proof that computation keeps types,
and nobody has one for these rules (the reason is under Step 1 in
[the plan](../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent)).

To see one that doesn't finish, from the root of the repository:

```sh
heather-k1 check lib/std/number/words.hthr --root lib --wire-out words.k1
(cd lean/k1 && lake build check) && lean/k1/.lake/build/bin/check words.k1 100000
```

## Log

- 2026-12-24: Equalities between large structures were the largest cause: `op(op(C))` and `C` in `lib/std/category/category.hthr` gave no answer
  after 5 million steps. The checker met the same question again in every context. Now it drops the variables that a question doesn't use
  (`K1/Thin.lean`, with a proof). `op_op` takes a second, and 214 declarations of `std` don't finish instead of 920.
- 2026-12-24: Large numbers. `gcd(1071, 462)` took more than 100,000 steps, because `*` and `/` went one step at a time. Now the checker finds
  out that a function is multiplication and works it out at once (`K1/Count.lean`, with a proof). It does so for `+`, `-`, `*`, `^`, `≤`, `=`, division
  and halving. Of the 147 that neither checker finished, 84 are left.
- 2026-12-24: Words. The checker finds out what a function does to the bits of a word, and then works it out for known words in one step (`K1/Word.lean`, with a
  proof by induction on the bits). The three of `number::words` and 21 of the 30 certificates of `bv_decide` are among the 30 that finish now. Of the 84, 54 are left.
- 2026-12-24: The first refusal, and it was wrong: `back_right` in [coming_back.hthr](../lib/native/owning/proofs/coming_back.hthr). The small Rust kernel accepts it.
  **Whoever writes the next checker will meet this too.** Take a structure with η, `struct Value { ty: Ty, val: F(ty) }`, and ask these two one after the other:

  1. `x.ty = mk(x.ty, x.val).ty`. Both sides are a projection, so the checker first compares what they project from: `x = mk(x.ty, x.val)`. By η that asks for the first fields, and so for question 1
     again, which is still open. A question that comes back to itself has to be a no there, or the checker never ends. So the inner `x = mk(…)` is a no as well. Then the checker computes `mk(…).ty` to `x.ty`, and question 1 is a yes.
  2. `x = mk(x.ty, x.val)`. If the no from inside of question 1 was remembered, this is refused. It is a yes: both fields are equal.

  So a no may be remembered only if it doesn't rest on a question that is still open. `same` in `K1/Checker.lean` keeps the outermost open question that a no rests on, and the example stands as a `#guard` in
  `K1/Accept.lean`. A yes was never affected, since each comes with a derivation.
