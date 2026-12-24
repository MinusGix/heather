---
title: `omega` takes a general rule before a special one
status: open
labels: [tactics,performance,classes]
area: language
created: 2026-12-24
updated: 2026-12-24
---

If two registered theorems are about the same claim, `omega` takes the first one, and the general one comes first. The table is sorted by the names in what a theorem is about, so
`N.Fits(n)` stands before `u64.Fits(n)`:

```heather
theorem fits_known<N: Natural>(n: ℕ, h: N.Fits(n)): N.limit = 0 ∨ n < N.limit { … }      // for any kind of number
theorem word64_fits(n: ℕ, h: u64.Fits(n)): n < 2 ^ 64 { h }                              // for `u64`

register omega fits_known;
register omega word64_fits;             // never used
```

The proofs are found with both. But with the general one they have the case that there is no limit, and `u64.limit` in place of `2 ^ 64`. For a power `omega` has theorems about its size. For `u64.limit` the small kernel counts up to it, and never finishes:

| `(i + 1).toNat() = i.toNat() + 1`, from `i.toNat() < len(xs)` and | Steps of the small kernel |
| --- | --- |
| `len(xs) < 2 ^ 64` | 100,000 |
| `Fits<u64>(len(xs))` with `word64_fits` alone | 100,000 |
| `Fits<u64>(len(xs))` with both | more than 12,800,000 |

## Cause

`applied` in `crates/elab-v2-arena/src/tactics/facts.rs` returns the first rule that fits. For a term all rules are used, and for an assumption or a goal only that one.

## Until then

The general theorem isn't registered. For an open `N` there are `N.whole(h)`, `N.fits_itself(x)` and `N.fits_less(h, le)` in [natural.hthr](../lib/std/num/natural.hthr), and eight rules for the four words in
[bitvec/natural.hthr](../lib/std/data/bitvec/natural.hthr).

## Done when

Of two rules the one that says more about the types comes first, as for instances. Then one general rule and one for `BitVec(w)` are enough.
