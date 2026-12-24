---
title: The small kernel doubles its work with each bit of a number in a word
status: open
labels: [kernel,performance,library]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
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
