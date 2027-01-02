---
title: Checking a shared sum of words can repeat both halves
status: open
labels: [bitvec,solver,tactics,perf]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## Reproduce

Check with `scripts/capped target/release/heather check --root lib --profile target/doubles.json --wire-out target/doubles.k1 target/doubles.hthr`. This example doubles four times.

```hthr
import std::tactic::bv_decide;

fn twice(x: BitVec(32)) → BitVec(32) { x.add(x) }

theorem double_4(x: BitVec(32)): twice(twice(twice(twice(x)))) = BitVec::mul(BitVec::of_nat(16), x) {
    by bv_decide
}
```

Compare 1, 2, 4, 6, 8, 10 and 12 calls, with the literal on the right set to the corresponding power of two. At 8, 10 and 12 calls `fedc95fe3` took 15,847, 58,889 and 230,955 elaboration steps. The doubling term has one new application each time. The wire declarations for these three proofs have 2,698, 2,752 and 2,806 bytes.

## Wave A regression

Fast checking took 28,559, 92,654 and 345,769 steps at 8, 10 and 12. With the same wire declarations and the same reduced import set the fast kernel at `1ab363b1e600` used 12,493, 13,759 and 15,025 steps. The Wave A checker used 29,101, 93,198 and 346,315. Reversing the experiment also reproduced the growth. The Wave A checker took 346,441 steps on the 12-call proof generated on master.

### Fast checking after `bc033af81`

The change first appeared at `01a5e2146` when the VM started reducing applications below binders. Folding the sum builds two induction hypotheses for one child. Sharing those hypotheses alone still left the applications of the resulting functions to be checked twice. The [tree test](../crates/k1-arena/tests/vm.rs) isolates this without any bit vectors.

On that input the VM can now give the original term back to the ordinary evaluator. Rechecking the same declarations at 8, 10 and 12 took 10,787, 12,179 and 13,571 steps. The proofs from master took 10,913, 12,305 and 13,697. Both runs of all seven proofs completed 78 VM comparisons apiece under `Arena::doubts` with none unfinished.

### Sharing between different children

Define `d0(x)` as `x`, `d1(x)` as `BitVec::mul(BitVec::of_nat(2), x)` and each subsequent function as the sum of its two predecessors applied to `x`. Keep the width at 32. Prove with `bv_decide` that `d20(x)` equals `BitVec::mul(BitVec::of_nat(17711), x)`. Below are step counts for checking the same wire proofs, with imported theorem bodies omitted. The proofs were made by an elaborator that shared repeated sums. Each addition uses two different children.

| Definition | Master `1ab363b1e600` | Wave A `bc033af81` | Detecting overlap |
| --- | ---: | ---: | ---: |
| `d4` | 11,617 | 7,350 | 8,277 |
| `d8` | 14,288 | 12,417 | 11,358 |
| `d12` | 17,452 | 39,001 | 15,289 |
| `d16` | 21,234 | 210,864 | 19,923 |
| `d20` | 23,780 | 1,374,161 | 23,531 |

Writing `d1(x)` as `x.add(x)` instead allowed the VM to recognize the repeated child at the bottom. At `d20` the cost fell to 22,169 steps on Wave A (22,030 on master). Both Wave A runs completed 55 VM comparisons with none unfinished.

Detecting overlap costs a little at `d4`. For this recurrence, seeing the same branching call again within two steps is enough to stop the repeated expansion. The VM returns to the ordinary evaluator with the original arguments. Its two saved addresses per call are hints and cannot stand for an answer. This run completed 105 VM comparisons with none unfinished.

The [tree test](../crates/k1-arena/tests/vm.rs) constructs each tree from the two preceding trees, starting with leaves containing 1 and 2. At height 16 the proof that their sum is 2,584 took 31,472 steps before and 1,746 after. The small kernel took 233,290. Both checkers also rejected an incorrect sum.

## 🔴 ALSO FAILING ON MASTER

At `1ab363b1e600165c73351bb27f336e1a42542938`, all seven examples passed normal checking. Elaboration took 15,849, 58,891 and 230,957 steps at 8, 10 and 12. The reference checker at the 5,000,000-step budget used for individual std declarations reached its limit on 7 of 7 proofs. For this measurement, load imported theorem statements and check the definitions, then use `Env::check_metered` separately for each proof. At `fedc95fe3` it reached the same limit on 6 of 7.

## Experiments

Factoring by a lemma that adds the coefficients in ℕ kept each of those seven examples within 49,000 small-kernel steps, but four larger examples with 16, 20, 24 and 32 calls reached the budget. Even a short proof can do too much work on a coefficient given as a large literal.
