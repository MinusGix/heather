---
title: The checker in Lean doesn't finish 84 proofs of std
status: open
labels: [kernel,soundness,perf]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The [checker in Lean](../lean/k1/README.md#a-checker-that-runs) is the only one with a proof that what it accepts follows the
rules. With 100,000 steps for each declaration it accepts 20,372 of the 20,498 in `std` (at `622ac901a`) and refuses none. With 1,000,000 steps for the other
126, it accepts 42 more. 84 are left. `x86` and `native` haven't been tried.

**The small Rust kernel doesn't finish these 84 either** (it had 20 million steps for each, and left 741). Only the fast kernel has
checked them. They are grouped by what they use, and I looked at the work of a few, not of each:

| Cause | Number | Which |
| --- | ---: | --- |
| Computing with words and bytes | 38 | `crypto`: 17 of AES, 11 of GCM and GHASH; `u32_montgomery`, `u64_montgomery` and `u32_barrett` in `number::words`, 4 in `memory::heap`, 2 in `world::error`, `mix_zero` |
| Certificates of `by bv_decide` | 30 | 24 of the tests in `tactic::bv::tests`, 5 in `text::utf8` (such as `read_write`), `Gcm::byte_back` |
| Worked examples with sets, maps and graphs | 16 | 12 in `graph::examples`, 3 in `memory::examples`, `both_need_three` |

**Next: words.** Both of the first two groups go through `BitVec` bit by bit. The fast kernel has eight operations on words
([`words.rs`](../crates/k1-arena/src/words.rs)) that it recognises by equations, such as `f (BCons k a x) (BCons k b y) = BCons k (g a b) (f x y)`.
`K1/Count.lean` already does this for numbers, with a proof. `Conv.put` is general enough for words: it replaces variables of any type,
also where the type of one mentions another. What each operation needs is its own theorem, by induction on the bits.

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
