---
title: The checker in Lean doesn't finish 1% of std
status: open
labels: [kernel,soundness,perf]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The [checker in Lean](../lean/k1/README.md#a-checker-that-runs) is the only one with a proof that what it accepts follows the
rules. With 100,000 steps for each declaration it accepts 20,284 of the 20,498 in `std` and refuses none. With 1,000,000 steps for the other
214, it accepts 64 more. 150 are left. `x86` and `native` haven't been tried.

**What neither this checker nor the small Rust kernel finishes** (the small one had 20 million steps for each, and left 741):
147 declarations. Only the fast kernel has checked these. They are grouped by what they use, not by a measurement of each.

| Cause | Number | Which |
| --- | ---: | --- |
| Certificates of `by bv_decide` | 43 | 35 of the tests in `tactic::bv::tests`, 6 in `text::utf8` (`read_scalar`, `write_read`), `Gcm::byte_back`, `worse_is_not_zero` |
| Computing with words and bytes | 58 | `crypto`: 19 of AES, 12 of GCM and GHASH; 7 in `number::words`, 6 in `text::edit_row` and `edit_row_is`, 6 in `text::utf8`, 4 in `memory::heap`, 2 in `world::error`, `mix_zero`, `reads_registers` |
| Large natural numbers | 26 | 8 in `number::reciprocal`, 6 in `number::limbs`, 2 each in `gcd`, `rsa` and `tactic::ground`, `barrett_computes`, `redc_example`, `order_of_two`, `the_table`, `euclid_computes`, `path_of_a_million` |
| Worked examples with sets, maps and graphs | 20 | 12 in `graph::examples`, 3 in `memory::examples`, 4 in `memory::heap`, `data::map::examples::missing` |

The fast kernel has [shortcuts](../docs/trust-base.md#shortcuts-in-the-fast-kernel) for the first three groups. This checker has none.

**Ideas:**

- **Numbers.** Check an equation such as `x + Succ(y) = Succ(x + y)` once, on unknown `x` and `y`, as the fast kernel does. A theorem in Lean
  can then conclude `1000 + 2345 = 3345` in one step. It needs that a derivation stays one when variables are replaced by terms. `K1/Rename.lean`
  proves it for new names, and numbers are only a little harder.
- **Words.** The same with the equations in `words.rs`.
- **Typing each term on the way again** is most of the work. It would not be needed with a proof that computation keeps types,
  and nobody has one for these rules (the reason is under Step 1 in
  [the plan](../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent)).

To see three that don't finish, from the root of the repository:

```sh
heather-k1 check lib/std/number/gcd.hthr --root lib --wire-out gcd.k1
(cd lean/k1 && lake build check) && lean/k1/.lake/build/bin/check gcd.k1 100000
```

## Log

- 2026-12-24: Equalities between large structures were the largest cause: `op(op(C))` and `C` in `lib/std/category/category.hthr` gave no answer
  after 5 million steps. The checker met the same question again in every context. Now it drops the variables that a question doesn't use
  (`K1/Thin.lean`, with a proof). `op_op` takes a second, and 214 declarations of `std` don't finish instead of 920.
