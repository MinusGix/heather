---
title: The small kernel doubles its work with each bit of a number in a word
status: closed
labels: [kernel,performance,library]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-29
---

```heather
theorem one(): (1: u64).toNat() = 1 { Refl() }
```

The fast kernel knows words and does this at once. The small one doesn't finish it in 5 million steps. For `(1: BitVec(n)).toNat() = 1` it needs twice as much with each bit:

| Bits | Steps |
| --- | --- |
| 4 | less than 10 thousand |
| 6 | less than 30 thousand |
| 9 | less than 300 thousand |
| 12 | less than 3 million |

**Two definitions in [core.hthr](../lib/std/data/bitvec/core.hthr) use a result twice.** A kernel that evaluates by name does the work for each use.

- `toNat` is `(ih + ih) + of_bit(b)`. With `ih * 2 + of_bit(b)` the example takes less than 100 thousand steps.
- `ofNat` takes half of the number and the last bit from one pair, `digit(x)`. Each step of `digit` uses the pair before it three times. So a larger number, such as 100, still doesn't finish.

With both written so that each result is used once, for numbers of 64 bits and there and back:

| Number | Steps |
| --- | --- |
| 1 | less than 30 thousand |
| 8 | less than 100 thousand |
| 100 | less than 1 million |
| 512 | less than 5 million |
| 4096 | more than 20 million, since it still counts in unary |

```heather
// Half of `x`, rounded down. `b` says whether one more is there already.
fn half_from(x: Nat) → Bool → Nat {
    match x {
        Zero => λ _ => 0,
        Succ(_) with (ih) => λ b => if b { Succ(ih(false)) } else { ih(true) }
    }
}
```

**I tried these as copies in a file of their own, and not in the library.** The fast kernel recognizes `toNat` and `ofNat` by the equations that they satisfy (`crates/k1-arena/src/words.rs`), and I don't know whether it
would still do so. Proofs that unfold them would change too.

**How often it matters.** With the change of [[small-kernel-opens-numbers-under-succ]] and what is proposed after it, 120 proofs of the heap and its hash table are left unfinished. In about 40 of those the last comparison is a number in a
word against a number, such as `(512: u64).toNat()` against `512`. I counted this from the printed comparisons, and didn't try whether they finish with new definitions.

The other way is a proof that doesn't compute. The value of a literal is a theorem already, `BitVec::toNat_ofNat_mod`, but it leaves `512 % 2^64 = 512`, and the small kernel doesn't finish that in 5 million steps either.

## Done when

`one` and the same with `512` finish in 200 thousand steps, or it is decided that such proofs rest on the fast kernel alone.

## What was done

Replaced `Pair<ℕ, Bool>` in `BitVec::digit` with a two-constructor inductive `BitVec::HalfStep { Even(q: ℕ), Odd(q: ℕ) }` so `advance_digit` uses `ih` once instead of three times (eliminating the $3^x$ blowup), and changed `BitVec::to_nat` from `(ih + ih) + Nat::of_bit(b)` to `Nat::of_bit(b) + ih * 2` so `ih` is forced once (eliminating the $2^n$ blowup). Extended `k1-arena`'s `Op::Digit`, `WordOp::OfNat`, and `WordOp::ToNat` recognizers (`crates/k1-arena/src/{fast.rs,words.rs}`) to justify both `Pair` and tagged `HalfStep` shapes as well as `mul`-based `to_nat`, and retired the private `HalfStep`/`bv_of_nat_fast`/`bv_weighted` stack in `lib/std/data/hash/swiss/ctrl.hthr`.

`BitVec::of_nat` keeps `BCons(k, odd_bit(x), ih(high_bits(x)))` at its head so unfolding `of_nat(n, e)` on a symbolic `e` (such as `x.lane(32, 3)` or `y.low()`) stops immediately at `BCons` instead of forcing `e` during elaboration. Measured small-kernel steps for `(x: u64).to_nat() = x { Refl() }` (guarded by `small_kernel_word_nat_is_linear` in `crates/k1-corpus/tests/damage.rs`):

| Number | Steps |
| --- | --- |
| 1 | 65,579 |
| 8 | 93,731 |
| 100 | 458,761 |
| 512 | 2,113,955 |

This removes 195 proofs from `crates/k1-cli/tests/unfinished/std.txt` (`654 → 459`, including 48 in `std::memory::heap`), with 0 regressions. Remaining unary proofs on larger literals (e.g. 4096) or exhaustive `Refl()` tables rest on the fast kernel.
