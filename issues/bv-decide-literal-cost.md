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

One early limit was shifts by an unknown amount. `(x >> y) <= x` with `y < 32` passed for 32 bits
(27 million steps). At 64 bits it needed more than 100 million. See the measurements below for the current costs.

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

At `1ab363b1e600165c73351bb27f336e1a42542938` the small kernel exhausted its 5,000,000 steps on 9 of 10 further examples. All ten passed normal checking. Load imported theorem statements as in the std test and measure each new proof separately with `Env::check_metered`. The first five belong in a file importing `std::tactic::bv_decide`, `std::num::nat` and `std::data::bitvec`. The last five need only the tactic.

| Claim | Bits | Bytes on master | Small kernel on master |
| --- | ---: | ---: | ---: |
| `x - ~y = x + y + 1` | 63 | 942,676 | limit |
| `~(x + y) + y = ~x` | 65 | 632,067 | limit |
| `3 * ~x = -(3 * x) - 3` | 8 | 82,448 | limit |
| `x + ~x = 1` | 1 | 4,255 | limit |
| `y = ~x` implies `y + x = -1` | 4 | 11,692 | limit |
| `x - x = 0` | 64 | 15,108 | limit |
| `1 + ~x = -x` | 64 | 284,588 | limit |
| `(~x + 1) xor y = y xor (-x)` | 64 | 576,030 | limit |
| `(x + y) - (x + y) = 0` | 8 | 4,278 | limit |
| `~x + 1 = -x` | 0 | 1,321 | 15,479 |

Bytes include the declaration, measured by encoding it alone. In this table `~x` means `x.complement()`.

## Wave A measurements

Measured on 2027-01-01 with a release checker and the usual kernel limit. The solver shares intermediate clauses. Short chains pass the checked result directly to the next step. Longer chains keep tree references. The VM also evaluates more of the computation inside a binder.

These are kernel step counts for the successful check of `neg(x) == complement(x) + 1`. Each column includes the changes to its left. Packing drops unused slots from the clauses. The VM also trims high zero words. The circuit keeps its original stride. Chains of up to 16 hints apply each propagation directly, within the same depth bound.

| Width | Before (`f51f8db12`) | Shared hints | With packed slots | Direct propagation | Choice of bit order |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 1,059,871 | 339,202 | 338,157 | 327,811 | 327,811 |
| 32 | 2,364,390 | 620,366 | 603,037 | 568,551 | 568,551 |
| 64 | 6,483,027 | 1,440,071 | 1,369,209 | 1,291,267 | 1,291,267 |
| 96 | 19,759,461 | 4,078,307 | 3,789,050 | 3,585,333 | 2,285,579 |
| 128 | 47,058,076 | 9,901,760 | 9,038,784 | 8,660,545 | 3,538,637 |
| 192 | 77,251,996 | 12,540,407 | 11,370,752 | 10,490,609 | 6,719,275 |
| 256 | ran out of fuel | 63,118,483 | 55,976,243 | 55,641,038 | 10,774,316 |

On a long proof the solver can try the high positions of each line first. It uses the remaining conflict budget and keeps the smaller estimated certificate. At 256 bits this brought the number of propagation hints after sharing from 135,754 to 11,840. Doubling the width from 64 to 128 now costs 2.1× the elaborator steps and 2.7× the kernel steps. The growth test can check both ratios again.

The two 64-bit versions of `x >> k <= x` took 1,843,429 steps for an arbitrary word `k` and 1,843,439 with `k < 64`. The earlier checker also accepted those two cases at 4,310,711 and 4,311,046 steps. A proof with several variable shifts can still exceed the budget. The CLI tests cover both that diagnostic and the 256-bit carry.

Run the check above with `--profile` and change the width as needed. For the shift use `theorem shift(x, k: BitVec(64)): BitVec::unsigned_le(BitVec::shift_right(x, BitVec::to_nat(k)), x) { by bv_decide }` and optionally add `h: BitVec::unsigned_lt(k, BitVec::of_nat(64))`. The damage test in `crates/k1-corpus/tests/bv_certificates.rs` checks both kinds of reference.

### Complementing a word

The last column in the carry table still uses a SAT proof. The new reader can apply a [theorem about complements](../lib/std/tactic/bv/sum.hthr) instead. In a separate run of `neg(x) == complement(x) + 1`, the fast kernel used 179 steps for one bit and 180 at 7, 16, 32, 64, 96, 128, 192 and 256 bits. The small kernel took 409 steps in each case. The reverse order with `1` first also has a direct proof. Changing the added constant to 2 at width 8 produced a counterexample.

The [growth tests](../crates/k1-bench/src/lib.rs) keep the original carry goal and add a second one that still needs a circuit. For two words `x` and `y`, the carry out of `x + y` equals the borrow out of `(x + y) - x`. The latter compares the truncated sum with `x`.

With the same small-kernel budget as in the table above, 5 of the 10 further examples passed. Subtracting a word from itself took 105 steps, subtracting a sum from itself took 194, adding 1 on the left took 158, the one-bit wrap took 5,441 and the empty word took 15,021. The other five still hit the limit. All ten passed normal checking.

### Sharing a shift

The [CLI tests](../crates/k1-cli/tests/bv_decide.rs) used to expect `(x ^ y) << k == (x << k) ^ (y << k)` to run out of steps for three 64-bit words. A second search reduced the number of propagation hints from 330,654 to 195,916, still too many. Moving the common shift outside the bitwise operation took the proof down to 5,605 kernel steps. This also works for AND and OR, including signed right shifts. In the width sweep all nine combinations checked at 1, 7, 8, 32, 64, 128 and 256 bits with an 8-bit count.

Keeping the equality that justified the rewrite brings the same XOR proof down to 505 steps in the fast kernel. The small kernel previously exhausted five million steps on its circuit proof. It now checks the equality in 1,146 steps. All 63 cases of the width sweep replayed in the small kernel in at most 590 steps each. The three [CLI examples](../crates/k1-cli/tests/bv_decide.rs) with different counts or directions still give counterexamples.

Three consecutive shifts can still be expensive. For `((x >> k) << k) >> k == x >> k` with both words 64 bits wide the successful check took 41,431,059 kernel steps. At 96 bits the checker still reports that it found a proof too long to check. The CLI test exercises that error and keeps the original 64-bit XOR example as a success case.
