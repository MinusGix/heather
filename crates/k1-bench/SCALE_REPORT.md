# Heather K1 scaling toward 20 million declarations

**74/74 curves, 296/296 timing points.** JR at `a76d51358` measured **4/4** `c0/k1` sizes with the 400M replay budget. The other 73 curves come from JN at `2618d7fda`. Two curves include checker limits, leaving **72 time fits**. The checks flagged 31 TIME, 2 RSS and 4 BYTES curves.

The two previously blocked sizes completed in **9.040 s** at 780 declarations and **17.982 s** at 1,560. The four-point time slope was 2.041. Both arena modes flagged RSS growth. All four BYTES flags came from the same data wire prefixes (p = 1.281).

## 🔴 ALSO FAILING ON MASTER

Both `fuel.c0/k1` workers at 780 and 1,560 declarations failed with `Fuel` at `src/scale/replay.rs:107` on `a76d51358`. The calibration function `spent` still tests 100M as its upper bound. Each budget is above 100M and at most 400M. Dashes mark the two unknown totals and their dependent projections. The full `--scale-suite` invokes these workers after timing. JR verified the individual points only. See the [16-crate gate](../../docs/kernel/k1-vs-legacy-perf-record.md#4-verification--trust-record).

The four checker limits returned timed rejections. Context passed at 80 binders in 12.074 ms and reached depth at 160. The open-domain control passed at 160. Ring passed at N = 1 and exhausted its budget at 2, 4 and 8. Calc and linarith both reached 64 steps. All four `live.cutsat` points completed, ending at 3.218 ms.

## Measurement procedure

JR used a cold release build on an AMD EPYC 9V74 with rustc 1.100.1. A separate legacy Clippy check overlapped the larger points. From the repository root, use an existing scratch directory `$DIR` for all workers.

```sh
cargo run --release -p heather-k1-bench -- --scale-point prepare.c0 1 "$DIR"
for n in 195 390 780 1560; do
    cargo run --release -p heather-k1-bench -- --scale-point c0/k1 "$n" "$DIR"
done
```

For calibration, replace `c0/k1` with `fuel.c0/k1` at the two largest sizes. JN supplied the other 82 fuel totals. JN ran timing workers sequentially after tests and Clippy, then used four calibration workers. The grids come from `src/scale.rs` and `src/scale/cases.rs`. For replay, run `prepare.FAMILY` with 4096 for dag and literal or 1 otherwise. Use b, 2b, 4b, D where D is the returned declaration count and b = floor(D/8).

## Before (IN) → After (JN, with JR for c0/k1)

IN comes from `03a361a0a` on base `32d2b1270` (AMD EPYC 9V74). JN ran on an Intel Xeon Platinum 8370C. Ratios include machine differences and changes to the corpus. Values above 1× mean the later run took less time. Source cases compare the largest shared size without a checker limit. Replay rows compare full batches. Each p uses its own four sizes.

| Curve | IN p | After p | IN → After N | IN ms | After ms | IN / After | After endpoint if different |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| live.bool | 3.015 | -0.339 | 8 | 1,060.522 | 0.720 | 1473.92× | — |
| live.cutsat | -0.030 | 0.068 | 8 | 1.655 | 3.218 | 0.51× | — |
| calc | — | 1.444 | 16 | 4.607 | 2.738 | 1.68× | 64 at 36.225 ms |
| calc.fit | 1.684 | 1.466 | 16 | 4.552 | 3.430 | 1.33× | — |
| linarith | — | 1.098 | 16 | 3.827 | 1.313 | 2.92× | 64 at 5.816 ms |
| linarith.fit | 1.668 | 0.820 | 16 | 3.490 | 0.840 | 4.16× | — |
| context | — | — | 40 | 1.699 | 4.423 | 0.38× | 160 limit |
| context.open | 0.921 | 0.904 | 160 | 0.039 | 0.040 | 0.98× | — |
| ring | — | — | 1 | 48.473 | 101.745 | 0.48× | 8 limit |
| num/arena | 1.576 | 1.176 | 1268 → 1489 | 1,087.230 | 792.711 | 1.37× | — |
| data/arena | 2.001 | 1.632 | 755 → 1598 | 332.603 | 1,508.683 | 0.22× | — |
| core/arena | 2.111 | 1.485 | 518 → 520 | 187.692 | 117.082 | 1.60× | — |
| tactic/arena | 2.163 | 1.478 | 433 | 88.078 | 74.555 | 1.18× | — |
| c0/encode | 1.242 | 1.046 | 933 → 1560 | 14.528 | 97.612 | 0.15× | — |
| c0/k1 | 1.203 | 2.041 | 933 → 1560 | 1,221.771 | 17,981.579 | 0.07× | JR |
| c0/arena | 1.066 | 1.642 | 933 → 1560 | 1,016.585 | 12,409.373 | 0.08× | — |
| c0/retain | 0.942 | 1.697 | 933 → 1560 | 631.565 | 11,799.242 | 0.05× | — |
| dag/arena | 1.065 | 0.940 | 4096 | 29.706 | 39.482 | 0.75× | — |

## Ten steepest completed time curves

Ranked by unrounded p. A dash means the case was outside the IN top ten.

| Rank | Curve | IN rank | After p | Last N | Last ms | Peak KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | core/k1 | 7 | 2.238 | 520 | 663.325 | 4268 |
| 2 | data/k1 | 5 | 2.146 | 1598 | 10,079.571 | 13460 |
| 3 | tactic/k1 | 2 | 2.095 | 433 | 218.453 | 4392 |
| 4 | c0/k1 | — | 2.041 | 1560 | 17,981.579 | 18100 |
| 5 | num/k1 | 8 | 2.033 | 1489 | 5,821.694 | 8964 |
| 6 | simp.local | — | 1.909 | 32 | 6.808 | 4292 |
| 7 | rw.local | — | 1.872 | 32 | 13.469 | 4628 |
| 8 | data/encode | — | 1.824 | 1598 | 60.061 | 18656 |
| 9 | data/retain | — | 1.770 | 1598 | 1,856.771 | 17660 |
| 10 | c0/retain | — | 1.697 | 1560 | 11,799.242 | 176896 |

## mathlib4 × 100 · 20 million declarations

The linear scenario repeats the final arena batch at its measured rate. The power scenario extrapolates the four-point slope. Neither measures mathlib4 directly.

| Arena batch | IN linear s | JN linear s | JN power s |
| --- | ---: | ---: | ---: |
| dag/arena | 145.0 | 192.8 | 116.2 |
| literal/arena | 7.4 | 11.6 | 47.4 |
| c0/arena | 21,791.7 | 159,094.5 | 68,874,521.3 |
| num/arena | 17,148.7 | 10,647.6 | 56,592.0 |
| data/arena | 8,810.7 | 18,882.1 | 7,372,315.6 |
| core/arena | 7,246.8 | 4,503.1 | 753,561.3 |
| tactic/arena | 4,068.3 | 3,443.6 | 583,489.8 |

## What ran

At JN, both terminal and JSON runs of `--scale-suite` stopped at 780 declarations, so the tables use individual workers. The JN Cloud VM had a four-CPU quota, 16 GiB of memory, Linux 6.18.64, GCC 14.2.0 and rustc 1.100.1.

Each point has its own process. Wall time excludes generation and parsing for source cases, includes module parsing and filesystem work for project builds, and includes checking and dropping replay results. After one warmup the median uses five samples, or three for warmups of at least 50 ms. Worker VmHWM includes setup, allocator retention and all repetitions. Wire preparation and fuel checks run in separate processes. Fuel is the minimum accepting shared replay budget. Binary search treats only Fuel as exhaustion. Expensive corpus points first test a previous boundary and its predecessor, falling back to search on any change. Checker fuel units differ.

Fit p by least squares on all four pairs of natural logs using actual N. TIME flags p > 1.25, BYTES uses the same threshold for stored bytes, and RSS flags a slope above 1.25, a peak of at least 1 GiB or a greater than threefold adjacent jump. LIMIT suppresses the time fit for mixed successes and resource failures. A slope on four inputs is a screening statistic. A change of proof strategy can make one exponent a poor summary.

- **Projects** have one shared class and operator instance, N siblings or N layers of width one or three, and a join. Each unit registers a row. Cold builds start with an empty project cache, with no OS cache flush. Warm builds and edits start from newly seeded caches. Edits change an opaque theorem body, an axiom type, a registration or a competing instance. Diamond cutoff edits the shared opaque theorem.
- **Elaboration** measures a shadowed let and equality rewrite chain among N binders, a direct arena check of N open domains, nested dependent record projection and η, and two-parent class diamonds. Instance tests exercise same-head candidates with a failing premise, missing queries and a chain of prerequisite dictionaries. Unification nests a delayed F(0) constraint solved under a lambda and separately rolls back flexible candidates with different missing premises. Mutual blocks have two families with N cross-recursive constructors each plus a leaf. Indexed matches have two scrutinees and N² arms, so even linear work per arm can flag.
- **Tactics** use N noise binders, floor(N/4)+1 inequalities and predecessor lowered to truncated subtraction for omega. Ring reverses N+1 variables in a square, then a cube at N ≥ 4. The sum control is degree one. Local simp scans for the last rule and local rw composes N rewrites. Global rules are registered and named explicitly. Misses leave a false endpoint. Calc and linarith use adjacent local bounds. Fit rows use 2, 4, 8 and 16 steps. Blocks measure N/8 separate eight-step proofs.
- **Live** uses checked Heather programs through TacRunner. Boolean conjunctions grow by atom count. LRAT and CDCL add redundant clauses and locals to a contradiction, CutSat grows context around a fixed certificate and search tries N wrong candidates before success. Snapshot uses a separate live TacHost producer with nested marks and reverse restores. Prefix measures a fixed two-atom proof after warming a module with N extra definitions. These are end-to-end theorem extensions, including bridge and final checks.
- **Replay** compares encoding, reference replay, arena replay and interned Arena::from_wire (retain). Synthetic proofs link dependent identity types through twelve nested applications per declaration or prove reflexivity near u64::MAX. Store opens packed data and reads all bodies. Real batches use dependency-ordered wire prefixes starting at floor(D/8), ending at the complete corpus. Core uses when.hthr, the others entry.hthr. Changing proof mix can dominate a corpus slope. Compare fuel per declaration and synthetic controls before attributing growth to the size of the checked environment.

## Four-point measurements

Each cell gives **N / median ns / peak KiB**. An exclamation mark marks a checker limit. No slope uses fewer than four points. A dash denotes an unavailable metric.

| Case | 1 | 2 | 3 | 4 | p | RSS p | Bytes p | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| project.wide | 8 / 49637923 / 4748 | 16 / 79118862 / 4684 | 32 / 162383103 / 5072 | 64 / 267599354 / 5516 | 0.833 | 0.076 | 0.855 | — |
| project.chain | 8 / 107696682 / 4456 | 16 / 130965623 / 4520 | 32 / 258148572 / 4776 | 64 / 505799371 / 5688 | 0.767 | 0.114 | 0.855 | — |
| project.diamond | 4 / 69097802 / 4800 | 8 / 135430045 / 4872 | 16 / 245628187 / 5644 | 32 / 665186562 / 7420 | 1.066 | 0.210 | 0.897 | — |
| project.warm | 8 / 2619970 / 4736 | 16 / 8336791 / 4868 | 32 / 18983187 / 5224 | 64 / 25275667 / 5656 | 1.100 | 0.087 | 0.855 | — |
| project.chain-warm | 16 / 6388645 / 4504 | 32 / 18882771 / 4824 | 64 / 60709347 / 5820 | 128 / 97944470 / 8676 | 1.350 | 0.311 | 0.920 | TIME |
| project.diamond-cut | 4 / 15067094 / 4692 | 8 / 17220484 / 4928 | 16 / 30259727 / 5644 | 32 / 51514936 / 7524 | 0.613 | 0.224 | 0.897 | — |
| project.opaque | 8 / 15849457 / 4728 | 16 / 16583882 / 4836 | 32 / 25919569 / 5028 | 64 / 39382379 / 5744 | 0.458 | 0.090 | 0.855 | — |
| project.signature | 8 / 51402939 / 4684 | 16 / 88954212 / 4848 | 32 / 138921549 / 5112 | 64 / 283856180 / 5640 | 0.804 | 0.088 | 0.854 | — |
| project.register | 8 / 11257588 / 4676 | 16 / 13206175 / 4880 | 32 / 31648256 / 4988 | 64 / 42783702 / 5556 | 0.704 | 0.078 | 0.851 | — |
| project.instance | 8 / 63352756 / 4680 | 16 / 55279982 / 4776 | 32 / 134041545 / 5076 | 64 / 265559925 / 5680 | 0.748 | 0.093 | 0.844 | — |
| context | 20 / 975748 / 4260 | 40 / 4423278 / 4388 | 80 / 12074128 / 5404 | 160 / 153468 / 4124 ! | — | 0.016 | — | LIMIT |
| context.open | 20 / 6065 / 2744 | 40 / 10864 / 2756 | 80 / 20419 / 2752 | 160 / 39700 / 2636 | 0.904 | -0.018 | — | — |
| context.fit | 6 / 131874 / 4088 | 12 / 348655 / 4296 | 24 / 1040439 / 4204 | 48 / 4584814 / 4724 | 1.694 | 0.059 | — | TIME |
| records | 4 / 52075 / 4016 | 8 / 129066 / 4144 | 12 / 252053 / 3952 | 16 / 414761 / 4080 | 1.490 | 0.001 | — | TIME |
| classes | 4 / 300583 / 3984 | 8 / 500497 / 4124 | 12 / 911195 / 4180 | 16 / 1804116 / 4240 | 1.242 | 0.044 | — | — |
| search.hit | 4 / 6320 / 3884 | 8 / 14540 / 3988 | 16 / 15419 / 3940 | 32 / 20289 / 4036 | 0.513 | 0.015 | — | — |
| search.miss | 4 / 4031 / 3948 | 8 / 6005 / 3980 | 16 / 10050 / 3988 | 32 / 18650 / 4044 | 0.737 | 0.011 | — | — |
| superclass | 2 / 9024 / 3740 | 4 / 12279 / 3900 | 8 / 22437 / 3788 | 16 / 51979 / 4120 | 0.845 | 0.038 | — | — |
| unify | 4 / 18000 / 3976 | 8 / 30729 / 3796 | 16 / 54576 / 4052 | 32 / 77326 / 3788 | 0.714 | -0.012 | — | — |
| unify.rollback | 4 / 12274 / 3756 | 8 / 16832 / 3944 | 16 / 26417 / 4032 | 32 / 50075 / 3868 | 0.674 | 0.016 | — | — |
| mutual | 4 / 50692 / 3824 | 8 / 86147 / 4000 | 16 / 158430 / 4048 | 32 / 312793 / 3940 | 0.876 | 0.015 | — | — |
| indexed | 4 / 159695 / 4060 | 8 / 215953 / 4044 | 16 / 481348 / 4060 | 32 / 2739609 / 4480 | 1.346 | 0.043 | — | TIME |
| omega | 4 / 64543297 / 6404 | 8 / 62034697 / 6940 | 16 / 96463284 / 8100 | 32 / 154018393 / 11408 | 0.440 | 0.272 | — | — |
| ring | 1 / 101744639 / 5496 | 2 / 112156399 / 5016 ! | 4 / 17429691 / 4796 ! | 8 / 30452628 / 4588 ! | — | -0.085 | — | LIMIT |
| ring.sum | 1 / 20693560 / 4852 | 2 / 21917672 / 4844 | 4 / 30618531 / 4980 | 8 / 69485644 / 7088 | 0.572 | 0.168 | — | — |
| simp.local | 4 / 167501 / 4160 | 8 / 423137 / 4260 | 16 / 3520777 / 4236 | 32 / 6808060 / 4292 | 1.909 | 0.013 | — | TIME |
| rw.local | 4 / 305655 / 4260 | 8 / 929500 / 4076 | 16 / 4674739 / 4208 | 32 / 13468699 / 4628 | 1.872 | 0.040 | — | TIME |
| simp.last | 8 / 112101 / 4040 | 16 / 163189 / 4084 | 32 / 787118 / 4088 | 64 / 424103 / 4396 | 0.803 | 0.037 | — | — |
| simp.miss | 8 / 75598 / 4252 | 16 / 110465 / 4292 | 32 / 188399 / 4412 | 64 / 1171966 / 4144 | 1.263 | -0.007 | — | TIME |
| rw.last | 4 / 170521 / 4088 | 8 / 309414 / 4300 | 16 / 1196653 / 4176 | 32 / 3501074 / 4548 | 1.503 | 0.042 | — | TIME |
| rw.miss | 4 / 52264 / 4004 | 8 / 86061 / 4192 | 16 / 188065 / 4360 | 32 / 892804 / 4172 | 1.341 | 0.023 | — | TIME |
| linarith | 8 / 560438 / 4384 | 16 / 1312603 / 4444 | 32 / 2368414 / 4616 | 64 / 5815879 / 5360 | 1.098 | 0.092 | — | — |
| calc | 8 / 2056294 / 4452 | 16 / 2738284 / 4568 | 32 / 11165174 / 4724 | 64 / 36225200 / 5364 | 1.444 | 0.086 | — | TIME |
| calc.fit | 2 / 186741 / 4360 | 4 / 364151 / 4380 | 8 / 1519064 / 4420 | 16 / 3429989 / 4536 | 1.466 | 0.018 | — | TIME |
| linarith.fit | 2 / 155166 / 4396 | 4 / 239876 / 4368 | 8 / 444448 / 4376 | 16 / 839744 / 4444 | 0.820 | 0.005 | — | — |
| calc.blocks | 8 / 811854 / 4388 | 16 / 2634161 / 4536 | 32 / 5405708 / 4452 | 64 / 14407892 / 4600 | 1.349 | 0.018 | — | TIME |
| linarith.blocks | 8 / 676842 / 4396 | 16 / 896859 / 4372 | 32 / 1761026 / 4452 | 64 / 7853172 / 4696 | 1.158 | 0.031 | — | — |
| live.bool | 1 / 2955166 / 5132 | 2 / 9014655 / 5732 | 4 / 59564487 / 7984 | 8 / 719525 / 5172 | -0.339 | 0.051 | — | — |
| live.lrat | 1 / 941775 / 5744 | 2 / 2067060 / 5944 | 4 / 2123025 / 5744 | 8 / 2602597 / 5944 | 0.444 | 0.010 | — | — |
| live.cdcl | 1 / 6466397 / 6736 | 2 / 9366893 / 6920 | 4 / 8613818 / 6852 | 8 / 15500613 / 7096 | 0.366 | 0.021 | — | — |
| live.cutsat | 1 / 2472344 / 36652 | 2 / 2758514 / 36660 | 4 / 2006984 / 36520 | 8 / 3217653 / 36848 | 0.068 | 0.002 | — | — |
| live.search | 1 / 516670 / 5152 | 2 / 765698 / 5224 | 4 / 1376654 / 5284 | 8 / 2088923 / 5196 | 0.689 | 0.005 | — | — |
| live.snapshot | 4 / 48502 / 4004 | 8 / 70549 / 3892 | 16 / 136477 / 4112 | 32 / 653571 / 4276 | 1.221 | 0.036 | — | — |
| live.prefix | 64 / 7590685 / 5592 | 128 / 7920408 / 5740 | 256 / 8373138 / 5696 | 512 / 6655547 / 5868 | -0.049 | 0.020 | — | — |
| dag/encode | 512 / 2230424 / 4024 | 1024 / 5669560 / 5456 | 2048 / 18005186 / 8324 | 4096 / 37620303 / 14628 | 1.390 | 0.620 | 1.000 | TIME |
| dag/k1 | 512 / 15174278 / 3324 | 1024 / 26693139 / 4068 | 2048 / 56568421 / 5836 | 4096 / 101089329 / 9256 | 0.929 | 0.495 | 1.000 | — |
| dag/arena | 512 / 5587730 / 3140 | 1024 / 10430213 / 3352 | 2048 / 20033479 / 4096 | 4096 / 39481663 / 5160 | 0.940 | 0.244 | 1.000 | — |
| dag/retain | 512 / 11900106 / 3336 | 1024 / 20955430 / 4468 | 2048 / 38583269 / 6424 | 4096 / 75439556 / 10492 | 0.887 | 0.548 | 1.000 | — |
| dag/store | 512 / 151604 / 3644 | 1024 / 264058 / 4476 | 2048 / 527020 / 6684 | 4096 / 1121588 / 11332 | 0.966 | 0.549 | 1.000 | — |
| literal/encode | 512 / 229049 / 2820 | 1024 / 1613649 / 2944 | 2048 / 927657 / 3544 | 4096 / 2002330 / 4784 | 0.859 | 0.256 | 1.000 | — |
| literal/k1 | 512 / 729426 / 2816 | 1024 / 3348854 / 2864 | 2048 / 5522583 / 3392 | 4096 / 9528060 / 4540 | 1.184 | 0.231 | 1.000 | — |
| literal/arena | 512 / 218258 / 2736 | 1024 / 439576 / 2760 | 2048 / 1086952 / 2936 | 4096 / 2383620 / 3080 | 1.165 | 0.060 | 1.000 | — |
| literal/retain | 512 / 335477 / 2736 | 1024 / 714066 / 2892 | 2048 / 6149419 / 2940 | 4096 / 5843269 / 3760 | 1.547 | 0.140 | 1.000 | TIME |
| literal/store | 512 / 46568 / 2880 | 1024 / 112687 / 3192 | 2048 / 186161 / 3704 | 4096 / 382332 / 5168 | 0.984 | 0.275 | 1.000 | — |
| c0/encode | 195 / 12741076 / 5740 | 390 / 21644867 / 9072 | 780 / 67574872 / 18080 | 1560 / 97611814 / 27868 | 1.046 | 0.783 | 0.961 | — |
| c0/k1 | 195 / 362865471 / 4852 | 390 / 789859246 / 6704 | 780 / 9039825451 / 12648 | 1560 / 17981578505 / 18100 | 2.041 | 0.661 | 0.961 | TIME |
| c0/arena | 195 / 416740660 / 7484 | 390 / 729884975 / 9940 | 780 / 2420338447 / 17372 | 1560 / 12409373173 / 141696 | 1.642 | 1.353 | 0.961 | TIME+RSS |
| c0/retain | 195 / 347457572 / 7436 | 390 / 735217796 / 10372 | 780 / 2407665902 / 17992 | 1560 / 11799242251 / 176896 | 1.697 | 1.451 | 0.961 | TIME+RSS |
| num/encode | 186 / 1650459 / 3252 | 372 / 6736622 / 5528 | 744 / 18572005 / 8648 | 1489 / 42268175 / 14196 | 1.549 | 0.702 | 1.036 | TIME |
| num/k1 | 186 / 94164187 / 3308 | 372 / 249877779 / 4400 | 744 / 1400639775 / 6688 | 1489 / 5821693533 / 8964 | 2.033 | 0.492 | 1.036 | TIME |
| num/arena | 186 / 65527446 / 3428 | 372 / 197554406 / 4820 | 744 / 387302952 / 6924 | 1489 / 792711467 / 12004 | 1.176 | 0.595 | 1.036 | — |
| num/retain | 186 / 75841364 / 3672 | 372 / 198310659 / 4780 | 744 / 404302363 / 7432 | 1489 / 943491356 / 12104 | 1.194 | 0.580 | 1.036 | — |
| data/encode | 199 / 1344439 / 3352 | 398 / 8236250 / 5544 | 796 / 29279857 / 10044 | 1598 / 60061216 / 18656 | 1.824 | 0.827 | 1.281 | TIME+BYTES |
| data/k1 | 199 / 102522467 / 3296 | 398 / 488815716 / 4528 | 796 / 1514641804 / 7520 | 1598 / 10079570876 / 13460 | 2.146 | 0.681 | 1.281 | TIME+BYTES |
| data/arena | 199 / 50421161 / 3356 | 398 / 202415198 / 4696 | 796 / 632653148 / 9720 | 1598 / 1508683337 / 17004 | 1.632 | 0.806 | 1.281 | TIME+BYTES |
| data/retain | 199 / 46933368 / 3372 | 398 / 206018245 / 4984 | 796 / 724211440 / 9848 | 1598 / 1856771012 / 17660 | 1.770 | 0.814 | 1.281 | TIME+BYTES |
| core/encode | 65 / 244628 / 2784 | 130 / 553782 / 2912 | 260 / 2444516 / 3628 | 520 / 6887346 / 5464 | 1.659 | 0.324 | 1.068 | TIME |
| core/k1 | 65 / 4988256 / 2716 | 130 / 9939011 / 2964 | 260 / 23018666 / 3260 | 520 / 663325158 / 4268 | 2.238 | 0.209 | 1.068 | TIME |
| core/arena | 65 / 4973197 / 2768 | 130 / 10438940 / 2800 | 260 / 23621190 / 3092 | 520 / 117081800 / 4900 | 1.485 | 0.261 | 1.068 | TIME |
| core/retain | 65 / 5404081 / 2928 | 130 / 10602533 / 3052 | 260 / 23416683 / 3004 | 520 / 129854798 / 4980 | 1.490 | 0.228 | 1.068 | TIME |
| tactic/encode | 54 / 190921 / 2728 | 108 / 400375 / 2980 | 216 / 2159649 / 3300 | 433 / 4114057 / 4580 | 1.570 | 0.239 | 1.146 | TIME |
| tactic/k1 | 54 / 4558616 / 2644 | 108 / 8635559 / 2860 | 216 / 162060320 / 3528 | 433 / 218453138 / 4392 | 2.095 | 0.250 | 1.146 | TIME |
| tactic/arena | 54 / 3754177 / 2868 | 108 / 9713825 / 2976 | 216 / 35241172 / 3432 | 433 / 74554713 / 4792 | 1.478 | 0.243 | 1.146 | TIME |
| tactic/retain | 54 / 3691767 / 2996 | 108 / 9026952 / 3060 | 216 / 39636851 / 3436 | 433 / 77120933 / 4872 | 1.527 | 0.227 | 1.146 | TIME |

## Project files and invalidation

Values follow the same four sizes. Bytes count the active segment and registry files referenced by each build. The cache may also contain superseded files.

| Case | Declarations | Checked modules | .k1s bytes | .k1r bytes |
| --- | ---: | ---: | ---: | ---: |
| project.wide | 15 / 23 / 39 / 71 | 10 / 18 / 34 / 66 | 5766 / 9726 / 17646 / 33486 | 1119 / 1974 / 3686 / 7110 |
| project.chain | 15 / 23 / 39 / 71 | 10 / 18 / 34 / 66 | 5766 / 9726 / 17646 / 33486 | 1119 / 1974 / 3686 / 7110 |
| project.diamond | 19 / 31 / 55 / 103 | 14 / 26 / 50 / 98 | 7746 / 13686 / 25566 / 49326 | 1546 / 2830 / 5398 / 10534 |
| project.warm | 15 / 23 / 39 / 71 | 0 / 0 / 0 / 0 | 5766 / 9726 / 17646 / 33486 | 1119 / 1974 / 3686 / 7110 |
| project.chain-warm | 23 / 39 / 71 / 135 | 0 / 0 / 0 / 0 | 9726 / 17646 / 33486 / 65166 | 1974 / 3686 / 7110 / 13987 |
| project.diamond-cut | 19 / 31 / 55 / 103 | 1 / 1 / 1 / 1 | 7746 / 13686 / 25566 / 49326 | 1546 / 2830 / 5398 / 10534 |
| project.opaque | 15 / 23 / 39 / 71 | 1 / 1 / 1 / 1 | 5766 / 9726 / 17646 / 33486 | 1119 / 1974 / 3686 / 7110 |
| project.signature | 15 / 23 / 39 / 71 | 10 / 18 / 34 / 66 | 5775 / 9735 / 17655 / 33495 | 1119 / 1974 / 3686 / 7110 |
| project.register | 15 / 23 / 39 / 71 | 1 / 1 / 1 / 1 | 5766 / 9726 / 17646 / 33486 | 1178 / 2033 / 3745 / 7169 |
| project.instance | 16 / 24 / 40 / 72 | 10 / 18 / 34 / 66 | 6331 / 10563 / 19027 / 35955 | 1147 / 2002 / 3714 / 7138 |

## Project scenarios for 20,000,000 declarations

These estimates hold the largest measured module and declaration mix fixed and scale linearly by declaration count. They include only active files. For edit rows this amounts to repeating the same edit across many separate projects. A single edit in one larger project can have a different invalidation radius.

| Case | ns/decl | Disk B/decl | Linear s | .k1s bytes | .k1r bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| project.wide | 3769004.986 | 571.775 | 75380.099718 | 9432676056 | 2002816901 |
| project.chain | 7123934.803 | 571.775 | 142478.696056 | 9432676056 | 2002816901 |
| project.diamond | 6458121.961 | 581.165 | 129162.439223 | 9577864078 | 2045436893 |
| project.warm | 355995.310 | 571.775 | 7119.906197 | 9432676056 | 2002816901 |
| project.chain-warm | 725514.593 | 586.319 | 14510.291852 | 9654222222 | 2072148148 |
| project.diamond-cut | 500145.010 | 581.165 | 10002.900194 | 9577864078 | 2045436893 |
| project.opaque | 554681.394 | 571.775 | 11093.627887 | 9432676056 | 2002816901 |
| project.signature | 3997974.366 | 571.901 | 79959.487324 | 9435211268 | 2002816901 |
| project.register | 602587.352 | 572.606 | 12051.747042 | 9432676056 | 2019436620 |
| project.instance | 3688332.292 | 598.514 | 73766.645833 | 9987500000 | 1982777778 |

## Replay inputs and verified fuel totals

Each checker consumed the same wire for a given prefix. Entries are exact batch totals in size order. A nominal block counts as one wire declaration. Store sizes are for separately packed interface/body envelopes.

| Input | Declarations | Wire bytes | K1 fuel | Arena fuel | Retained arena fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| dag | 512 / 1024 / 2048 / 4096 | 75304 / 150568 / 301096 / 602152 | 164349 / 328701 / 657405 / 1314813 | 151550 / 303102 / 606206 / 1212414 | 116222 / 232446 / 464894 / 929790 |
| literal | 512 / 1024 / 2048 / 4096 | 22029 / 44045 / 88077 / 176141 | 9728 / 19456 / 38912 / 77824 | 9728 / 19456 / 38912 / 77824 | 7168 / 14336 / 28672 / 57344 |
| c0 | 195 / 390 / 780 / 1560 | 194919 / 361427 / 882573 / 1331807 | 6450180 / 14001737 / — / — | 2298384 / 3953535 / 12849116 / 50854672 | 1939639 / 3439869 / 11903969 / 49688657 |
| num | 186 / 372 / 744 / 1489 | 64675 / 169917 / 324309 / 571547 | 992156 / 2710295 / 12891150 / 51810682 | 424702 / 1087131 / 2250195 / 6070538 | 424358 / 1085784 / 2246636 / 6039320 |
| data | 199 / 398 / 796 / 1598 | 65784 / 177330 / 439907 / 942630 | 845379 / 4179527 / 12895751 / 74978416 | 266542 / 1003864 / 3196782 / 8664101 | 266151 / 1002783 / 3193958 / 8657177 |
| core | 65 / 130 / 260 / 520 | 17859 / 30503 / 65325 / 163557 | 35202 / 82169 / 218491 / 4253214 | 29994 / 55121 / 135099 / 548367 | 29984 / 55062 / 134921 / 547762 |
| tactic | 54 / 108 / 216 / 433 | 11299 / 22261 / 53997 / 119068 | 29591 / 59744 / 1151726 / 1757575 | 22005 / 42162 / 189960 / 475425 | 21999 / 42135 / 189803 / 474985 |

dag/store bytes — 133647 / 267279 / 534543 / 1069071.

literal/store bytes — 57368 / 114712 / 229400 / 458776.

## Replay scenarios for 20,000,000 declarations

For each largest replay-family batch of D declarations the constant-rate scenario multiplies exact batch totals by 20,000,000 / D. The last column instead multiplies measured seconds by (20,000,000 / D)^p. Rates and seconds are rounded for display, projected bytes and fuel to the nearest unit. The exact inputs are above. These are sensitivity calculations. Repeating a process baseline in the RSS column inflates it, and allocator reuse, corpus composition and kernel limits make a single 20M-declaration process a different experiment. In particular the default wire limit is 100,000 declarations per file. The power scenario for a heterogeneous prefix can be wildly misleading. No analogous declaration forecast is implied by doubling atoms or local binders.

| Case | ns/decl | B/decl | RSS B/decl | Fuel/decl | Linear s | Bytes | RSS bytes | Fuel | Power s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dag/encode | 9184.644 | 147.010 | 3657.000 | — | 183.692886 | 2940195312 | 73140000000 | — | 5023.450766 |
| dag/k1 | 24680.012 | 147.010 | 2314.000 | 320.999 | 493.600239 | 2940195312 | 46280000000 | 6419985352 | 270.375269 |
| dag/arena | 9639.078 | 147.010 | 1290.000 | 296.000 | 192.781558 | 2940195312 | 25800000000 | 5919990234 | 116.222665 |
| dag/retain | 18417.860 | 147.010 | 2623.000 | 227.000 | 368.357207 | 2940195312 | 52460000000 | 4539990234 | 141.517824 |
| dag/store | 273.825 | 261.004 | 2833.000 | — | 5.476504 | 5220073242 | 56660000000 | — | 4.097627 |
| literal/encode | 488.850 | 43.003 | 1196.000 | — | 9.777002 | 860063477 | 23920000000 | — | 2.939879 |
| literal/k1 | 2326.187 | 43.003 | 1135.000 | 19.000 | 46.523730 | 860063477 | 22700000000 | 380000000 | 222.721925 |
| literal/arena | 581.938 | 43.003 | 770.000 | 19.000 | 11.638770 | 860063477 | 15400000000 | 380000000 | 47.395313 |
| literal/retain | 1426.579 | 43.003 | 940.000 | 14.000 | 28.531587 | 860063477 | 18800000000 | 280000000 | 2981.444108 |
| literal/store | 93.343 | 112.006 | 1292.000 | — | 1.866855 | 2240117188 | 25840000000 | — | 1.624770 |
| c0/encode | 62571.676 | 853.722 | 18292.841 | — | 1251.433513 | 17074448718 | 365856820513 | — | 1924.803684 |
| c0/k1 | 11526652.888 | 853.722 | 11881.026 | — | 230533.057756 | 17074448718 | 237620512821 | — | 4353485165.114117 |
| c0/arena | 7954726.393 | 853.722 | 93010.708 | 32599.149 | 159094.527859 | 17074448718 | 1860214153846 | 651982974359 | 68874521.339222 |
| c0/retain | 7563616.828 | 853.722 | 116116.349 | 31851.703 | 151272.336551 | 17074448718 | 2322326974359 | 637034064103 | 110246975.784059 |
| num/encode | 28386.954 | 383.846 | 9762.729 | — | 567.739087 | 7676924110 | 195254586971 | — | 105236.028953 |
| num/k1 | 3909800.895 | 383.846 | 6164.631 | 34795.623 | 78196.017905 | 7676924110 | 123292625923 | 695912451310 | 1439211337.832548 |
| num/arena | 532378.420 | 383.846 | 8255.269 | 4076.923 | 10647.568395 | 7676924110 | 165105386165 | 81538455339 | 56591.960776 |
| num/retain | 633640.938 | 383.846 | 8324.040 | 4055.957 | 12672.818751 | 7676924110 | 166480805910 | 81119140363 | 79740.881957 |
| data/encode | 37585.242 | 589.881 | 11954.783 | — | 751.704831 | 11797622028 | 239095669587 | — | 1787774.102166 |
| data/k1 | 6307616.318 | 589.881 | 8625.181 | 46920.160 | 126152.326358 | 11797622028 | 172503629537 | 938403204005 | 6241929036.264370 |
| data/arena | 944107.220 | 589.881 | 10896.180 | 5421.840 | 18882.144393 | 11797622028 | 217923604506 | 108436808511 | 7372315.574775 |
| data/retain | 1161934.300 | 589.881 | 11316.546 | 5417.508 | 23238.686008 | 11797622028 | 226330913642 | 108350150188 | 33231423.261152 |
| core/encode | 13244.896 | 314.533 | 10759.877 | — | 264.897923 | 6290653846 | 215197538462 | — | 277781.154470 |
| core/k1 | 1275625.304 | 314.533 | 8404.677 | 8179.258 | 25512.506077 | 6290653846 | 168093538462 | 163585153846 | 12064845522.158810 |
| core/arena | 225157.308 | 314.533 | 9649.231 | 1054.552 | 4503.146154 | 6290653846 | 192984615385 | 21091038462 | 753561.310396 |
| core/retain | 249720.765 | 314.533 | 9806.769 | 1053.388 | 4994.415308 | 6290653846 | 196135384615 | 21067769231 | 884374.461130 |
| tactic/encode | 9501.286 | 274.984 | 10831.224 | — | 190.025727 | 5499676674 | 216624480370 | — | 86896.668019 |
| tactic/k1 | 504510.711 | 274.984 | 10386.624 | 4059.065 | 10090.214226 | 5499676674 | 207732471132 | 81181293303 | 1298048483.887633 |
| tactic/arena | 172181.785 | 274.984 | 11332.582 | 1097.979 | 3443.635704 | 5499676674 | 226651639723 | 21959584296 | 583489.819991 |
| tactic/retain | 178108.390 | 274.984 | 11521.774 | 1096.963 | 3562.167806 | 5499676674 | 230435473441 | 21939260970 | 1025580.775495 |
