---
title: Repeating the same decrease proof under many guards exhausts omega
status: closed
labels: [perf,omega,decreases]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

A clean checkout of `master` at `1ab363b1e600` rejected the one case tried. The fast checker reported `omega: exhausted fuel or structural limit` at the last call. The same case failed on the Wave A branch.

Use the `elab/decreases wf recursion` generator in `crates/k1-bench/src/scale.rs` with 32 arms, import `std::word` and check the resulting file with `scripts/capped target/release/heather check --root lib`. The function returns zero when `k == 0`, tests `k == i` for each `i` from 1 to 31, and returns `i + step_down(k - 1)` on a match. The last branch returns `1 + step_down(k - 1)`.

## Done when

The checker accepts the 32-arm function without raising the limits, still rejects a call on the unchanged argument, and the generated equation checks.

## Checked on perf/100x-wave-a

When the first arithmetic guard proves the strict decrease, its certificate can be reused under every later guard. If that attempt fails, the solver discards it and tries the rest of the context. No budget changed.

All 13 tests in `scripts/test --release -p heather-k1-cli --test recursion` passed, including the generated equation of the 32-arm definition, the case where only the last guard suffices and a refusal for an unchanged argument. The 16-arm benchmark took 96,211 elaborator steps and 68,224 kernel steps, down from 316,180 and 1,349,123 in this workspace. Its wire size fell from 213,274 to 38,939 bytes. These measurements include the changes to the equation builder and the VM.

## 🔴 ALSO FAILING ON MASTER

The same generator with 64 arms fails on the final call in a clean checkout of `master` at `1ab363b1e600165c73351bb27f336e1a42542938` (1 of 1). On the branch, 48 arms check and 64 still fail after the first improvement. Check the larger case and ensure that no proof can cross a change to a guard it uses.

## Reusing the earlier proof

On the branch, a call now reuses a proof when both its goal and every local declaration through its last dependency agree. Leaving a failed elaboration attempt also drops its saved proofs. The 64-arm case passed with 855,609 elaboration steps and 132,258 kernel steps. In the negative example the two branches have goals at the same depth, but only the first has the guard `0 < k`. The second still reports the counterexample `k = 0`.

The recursion, loop-exit and loop-invariant tests all passed (17 of 17). The scale case now goes up to 64 arms. Look next at what happens to saved conditions on leaving a nested arm. The 32-arm case took 212,521 elaboration steps, about one quarter as many as the 64-arm case.

## 🔴 ALSO FAILING ON MASTER

Both longer extensions of the same generator failed on `master` at `1ab363b1e600165c73351bb27f336e1a42542938` (2 of 2). At 96 arms `omega` hit its limit on the final call. At 128 arms the parser refused the expression at `k == 109` before elaboration on both versions. The comparison below covers inputs within the parser's limit.

## Saving a test for later

Leaving an arm used to substitute its proofs into every nested condition in case a later proof asked for one. The elaborator now records the proofs once per arm. When a proof looks up a test it substitutes the facts of the innermost arm first. A failed attempt drops the record along with the tests it introduced.

| Arms | Elaboration at `d110ca07b` | With deferred substitutions | Kernel |
|---:|---:|---:|---:|
| 16 | 80,219 | 73,238 | 68,610 |
| 32 | 212,521 | 154,524 | 89,826 |
| 64 | 855,609 | 383,260 | 132,258 |
| 96 | unmeasured | 700,060 | 174,690 |

The first three kernel counts were unchanged. Keeping all proof arguments as applications made the 64-arm case cost 102,996,646 kernel steps, so the terms themselves still get the substitutions when leaving the arm.
