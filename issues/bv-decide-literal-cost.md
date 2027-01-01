---
title: "bv_decide: shifts by an unknown amount at 64 bits"
status: closed
labels: [bitvec,solver,tactics,perf]
area: tactics
created: 2026-11-17
updated: 2027-01-01
milestone: [tac-arith]
---

A proof by `bv_decide` is a long list of steps, and the kernel follows each hint in it. One hint costs a few hundred
kernel steps for a small claim and about a thousand at 1,700 variables, because a clause is one long word with two bits
for each variable, combined 64 bits at a time.

The limit that people meet is shifts by an unknown amount. `(x >> y) <= x` with `y < 32` passes for 32 bits
(27 million steps). For 64 bits it needs more than 100 million.

The width alone does it too. `neg(x) == complement(x) + 1`, in millions of kernel steps:

| bits | 16 | 32 | 64 | 96 | 128 | 192 | 256 |
|---|---:|---:|---:|---:|---:|---:|---:|
| | 1.4 | 3.0 | 8.0 | 22 | 51 | 83 | over 200 |

`scripts/perf` and the growth test have this as "bv_decide, carries". Where a claim is about numbers, lemmas for
every width are the way out: with those in `std/data/bitvec/sresize.hthr` the proofs about division at 129 bits
need less than a hundredth of the steps.

Ideas, none measured in K1: number the variables so that those used together are close, number them again for each
step, or store short clauses as lists. For the old kernel a list was faster than one long number, and in K1 it is the other way round.

The text before the move to K1: `git show legacy-final-2026-12:issues/bv-decide-literal-cost.md`.

## 🔴 ALSO FAILING ON MASTER

In a clean checkout of `master` at `1ab363b1e600`, the 256-bit carry proof failed (1 of 1) with the ordinary kernel fuel limit. It also failed on `perf/100x-wave-a` at `f51f8db12`. Use `scripts/capped target/release/heather check --root lib` on this file.

```hthr
import std::tactic::bv_decide;
theorem carries_256(x: BitVec(256)): BitVec::neg(x) == BitVec::add(BitVec::complement(x), BitVec::of_nat(1)) { by bv_decide }
```

## Wave A measurements

Measured on 2027-01-01 with a release checker and the usual kernel limit. The solver shares intermediate clauses. Short chains pass the checked result directly to the next step. Longer chains keep tree references. The VM also evaluates more of the computation inside a binder.

These are cumulative kernel step counts for `neg(x) == complement(x) + 1`. The last run also drops unused slots from the clauses and trims high zero words in the VM. The circuit keeps its original stride.

| Width | Before (`f51f8db12`) | Shared hints | With packed slots |
| ---: | ---: | ---: | ---: |
| 16 | 1,059,871 | 339,202 | 338,157 |
| 32 | 2,364,390 | 620,366 | 603,037 |
| 64 | 6,483,027 | 1,440,071 | 1,369,209 |
| 96 | 19,759,461 | 4,078,307 | 3,789,050 |
| 128 | 47,058,076 | 9,901,760 | 9,038,784 |
| 192 | 77,251,996 | 12,540,407 | 11,370,752 |
| 256 | ran out of fuel | 63,118,483 | 55,976,243 |

The two 64-bit versions of `x >> k <= x` took 1,849,896 steps for an arbitrary word `k` and 1,849,906 with `k < 64`. The earlier checker also accepted those two cases at 4,310,711 and 4,311,046 steps. A proof with several variable shifts can still exceed the budget. The CLI tests cover both that diagnostic and the 256-bit carry.

Run the check above with `--profile` and change the width as needed. For the shift use `theorem shift(x, k: BitVec(64)): BitVec::unsigned_le(BitVec::shift_right(x, BitVec::to_nat(k)), x) { by bv_decide }` and optionally add `h: BitVec::unsigned_lt(k, BitVec::of_nat(64))`. The damage test in `crates/k1-corpus/tests/bv_certificates.rs` checks both kinds of reference.
