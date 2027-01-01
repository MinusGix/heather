---
title: "bv_decide: shifts by an unknown amount at 64 bits"
status: open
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
