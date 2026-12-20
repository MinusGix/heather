# Heather K1 scaling toward 20 million declarations

**Partial remeasurement at `21e108a75` (IZ).** Both suite commands aborted. Running the release workers individually recovered 279 of 296 points, including three ring rejections. Of 74 curves, 68 support time fits, ring hit a checker limit, context lacks its final timing and four C0 curves are blocked. The recovered curves have 23 TIME, 0 RSS and 0 BYTES flags.

**Eight-atom `live.bool` fell from 1,060.522 to 0.603 ms** (1,758× faster). Peak RSS fell from 95,616 to 5,092 KiB. Four atoms took 25.629 ms. Above four distinct atoms, `k1-tactics/src/live.rs` first checks convertibility. This goal closes by reflexivity. The resulting p of -0.167 spans two strategies and says little about larger formulas requiring CDCL.

## Before (IN) → after (IZ)

IN uses the published measurements in `03a361a0a` against base `32d2b1270`. IZ includes the changes through `21e108a75`. Times compare the largest shared successful size for source cases and each full batch for replay. Ratios above 1 mean faster. Three full batches grew by two declarations, so their ratios include changes in proof mix. The p columns use each full four-point grid.

| Curve | IN p | IZ p | IN → IZ N | IN ms | IZ ms | IN / IZ | IZ endpoint |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| live.bool | 3.015 | -0.167 | 8 | 1,060.522 | 0.603 | 1758.13× | — |
| calc | — | 1.623 | 16 | 4.607 | 1.540 | 2.99× | 64 at 16.292 ms |
| calc.fit | 1.684 | 1.304 | 16 | 4.552 | 1.653 | 2.75× | — |
| linarith | — | 1.043 | 16 | 3.827 | 0.560 | 6.84× | 64 at 2.570 ms |
| linarith.fit | 1.668 | 0.891 | 16 | 3.490 | 0.562 | 6.21× | — |
| context | — | — | 40 | 1.699 | 1.634 | 1.04× | 160 depth |
| num/arena | 1.576 | 1.088 | 1268 → 1270 | 1,087.230 | 319.107 | 3.41× | — |
| data/arena | 2.001 | 1.740 | 755 → 757 | 332.603 | 136.727 | 2.43× | — |
| core/arena | 2.111 | 1.465 | 518 → 520 | 187.692 | 56.851 | 3.30× | — |
| tactic/arena | 2.163 | 1.593 | 433 | 88.078 | 46.920 | 1.88× | — |
| c0/arena | 1.066 | — | 933 | 1,016.585 | — | — | blocked |
| dag/arena | 1.065 | 1.006 | 4096 | 29.706 | 28.608 | 1.04× | — |

IN rejected calc and linarith at 32 and 64 steps. Both now pass through 64. Context now checks 80 binders in 5.450 ms. At 160 the checker reports `tactic kernel: Depth` where IN reported `telescope too long`. The separate open-domain control succeeds at 160.

## Ten steepest completed time curves

Ranked by unrounded p. “New” means outside the IN top ten. The table excludes all incomplete and limited curves.

| Rank | Curve | IN rank | IZ p | Last N | Last ms | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | core/k1 | 7 | 2.201 | 520 | 244.836 | 4180 |
| 2 | data/k1 | 5 | 2.054 | 757 | 366.269 | 5300 |
| 3 | tactic/k1 | 2 | 2.016 | 433 | 106.261 | 4184 |
| 4 | rw.local | new | 1.757 | 32 | 8.053 | 4456 |
| 5 | num/k1 | 8 | 1.740 | 1270 | 1,424.103 | 7608 |
| 6 | data/arena | 6 | 1.740 | 757 | 136.727 | 6196 |
| 7 | data/retain | new | 1.723 | 757 | 141.608 | 6260 |
| 8 | calc | new | 1.623 | 64 | 16.292 | 5356 |
| 9 | tactic/encode | new | 1.594 | 433 | 4.986 | 4504 |
| 10 | tactic/arena | 3 | 1.593 | 433 | 46.920 | 4708 |

## mathlib4 × 100 · 20 million declarations

At the final measured arena rate, replaying 20 million declarations would take the following times. These scenarios repeat a fixed proof mix. The power column shows how far the four-point slope can move the estimate. Neither scenario measures mathlib4 itself.

| Arena batch | IN linear s | IZ linear s | IZ power s |
| --- | ---: | ---: | ---: |
| dag/arena | 145.0 | 139.7 | 146.6 |
| literal/arena | 7.4 | 8.5 | 14.3 |
| num/arena | 17,148.7 | 5,025.3 | 11,756.8 |
| data/arena | 8,810.7 | 3,612.3 | 6,732,721.5 |
| core/arena | 7,246.8 | 2,186.6 | 296,179.7 |
| tactic/arena | 4,068.3 | 2,167.2 | 1,262,590.8 |
| c0/arena | 21,791.7 | — | — |

## 🔴 ALSO FAILING ON MASTER

All six failures below reproduced on unmodified master `21e108a75` with GCC 14.2.0. The requested four-thread test commands stopped at the benchmark and full_c0 respectively. Reruns with `--no-fail-fast` covered all targets using a warm Cargo cache. The 14-package run had **806 passed, 1 failed, 9 ignored**, including a pass for the CLI owned tamper test. Corpus had **35 passed, 5 failed, 9 ignored**. All-target Clippy passed for all 15 packages with `--no-deps` and `-D warnings` after installing the missing component.

| Failed test | Location under crates/ | Observed failure |
| --- | ---: | ---: |
| `scale::cases::generated_inputs` | `k1-bench/src/scale/cases.rs:368:31` | `called Result::unwrap_err() on an Ok value: ()` at context 80 |
| `full_c0` | `k1-corpus/tests/full_c0.rs:563:17` | `full/c0/entry.hthr:110:1: error: no instance` at `fn decodeId → CheckedDecode<Nat>` |
| `wave7` | `k1-corpus/tests/wave7.rs:81:9` | `decls.len()` was 215, expected 213 |
| `wave8` | `k1-corpus/tests/wave8.rs:108:9` | `decls.len()` was 213, expected 211 |
| `wave9` | `k1-corpus/tests/wave9.rs:119:5` | `decls.len()` was 232, expected 230 |
| `wave10` | `k1-corpus/tests/wave10.rs:128:5` | `decls.len()` was 256, expected 254 |

## Measurement recovery

Both terminal and JSON commands exited 101 at `context N=80` before printing results. The worker assumes that context, calc and linarith at N ≥ 64 always fail with `telescope too long`. It panics on success at context 80 and both 64-step proofs, and on a different error at context 160.

The tables use a separate pass after tests finished. Run `target/release/heather-k1-bench --scale-point CASE N DIR` once per cell with a shared scratch directory. Follow the grids in `src/scale.rs`. For context 80 and 160, calc 64 and linarith 64, append `.fit` to the case name. These names generate identical source at the same N in `src/scale/cases.rs` and bypass the stale assertion. Context 160 still panics, so its timing and RSS are unavailable. No Rust changes were used.

For each replay family, first run `prepare.FAMILY` with 4096 for dag and literal or 1 otherwise. Use the returned count D and prefixes b, 2b, 4b, D with b = floor(D/8). After timing, run `fuel.FAMILY/OP` for k1, arena and retain with four workers. `prepare.c0` fails at `src/scale/replay.rs:39:33` with `no instance` in entry, span 3829–3961. This prevents all 16 encode, k1, arena and retain points. All 72 available fuel totals and all replay byte counts matched a separate worker pass. No IN data fills the C0 gaps.

## What ran

The requested revision is `21e108a75`. Run `cargo run --release -p heather-k1-bench -- --scale-suite --json` from the repository root. Omit `--json` for the terminal tables. The machine reported an AMD EPYC 9V74, a four-CPU quota, 16 GiB of memory, Linux 6.18.64 and rustc 1.100.1. Inputs are deterministic. CPU scheduling, hashing, page cache and filesystem latency can change results.

Each point has its own process. Wall time excludes generation and parsing for source cases, includes module parsing and filesystem work for project builds, and includes checking and dropping replay results. After one warmup the median uses five samples, or three for warmups of at least 50 ms. Worker VmHWM includes setup, allocator retention and all repetitions. Wire preparation and fuel checks run in separate processes. Fuel is the minimum accepting shared replay budget. Binary search treats only Fuel as exhaustion. Expensive corpus points first test a previous boundary and its predecessor, falling back to search on any change. Checker fuel units differ.

Fit p by least squares on all four pairs of natural logs using actual N. TIME flags p > 1.25, BYTES uses the same threshold for stored bytes, and RSS flags a slope above 1.25, a peak of at least 1 GiB or a greater than threefold adjacent jump. LIMIT suppresses the time fit for mixed successes and resource failures. A slope on four inputs is a screening statistic. A change of proof strategy can make one exponent a poor summary.

- **Projects** have one shared class and operator instance, N siblings or N layers of width one or three, and a join. Each unit registers a row. Cold builds start with an empty project cache, with no OS cache flush. Warm builds and edits start from newly seeded caches. Edits change an opaque theorem body, an axiom type, a registration or a competing instance. Diamond cutoff edits the shared opaque theorem.
- **Elaboration** measures a shadowed let and equality rewrite chain among N binders, a direct arena check of N open domains, nested dependent record projection and η, and two-parent class diamonds. Instance tests exercise same-head candidates with a failing premise, missing queries and a chain of prerequisite dictionaries. Unification nests a delayed F(0) constraint solved under a lambda and separately rolls back flexible candidates with different missing premises. Mutual blocks have two families with N cross-recursive constructors each plus a leaf. Indexed matches have two scrutinees and N² arms, so even linear work per arm can flag.
- **Tactics** use N noise binders, floor(N/4)+1 inequalities and predecessor lowered to truncated subtraction for omega. Ring reverses N+1 variables in a square, then a cube at N ≥ 4. The sum control is degree one. Local simp scans for the last rule and local rw composes N rewrites. Global rules are registered and named explicitly. Misses leave a false endpoint. Calc and linarith use adjacent local bounds. Fit rows use 2, 4, 8 and 16 steps. Blocks measure N/8 separate eight-step proofs.
- **Live** uses checked Heather programs through TacRunner. Boolean conjunctions grow by atom count. LRAT and CDCL add redundant clauses and locals to a contradiction, CutSat grows context around a fixed certificate and search tries N wrong candidates before success. Snapshot uses a separate live TacHost producer with nested marks and reverse restores. Prefix measures a fixed two-atom proof after warming a module with N extra definitions. These are end-to-end theorem extensions, including bridge and final checks.
- **Replay** compares encoding, reference replay, arena replay and interned Arena::from_wire (retain). Synthetic proofs link dependent identity types through twelve nested applications per declaration or prove reflexivity near u64::MAX. Store opens packed data and reads all bodies. Real batches use dependency-ordered wire prefixes starting at floor(D/8), ending at the complete corpus. Core uses when.hthr, the others entry.hthr. Changing proof mix can dominate a corpus slope. Compare fuel per declaration and synthetic controls before attributing growth to the size of the checked environment.

## Four-point measurements

Each cell gives **N / median ns / peak KiB**. An exclamation mark marks a checker limit. PARTIAL means at least one worker panicked. No slope uses fewer than four points. A dash denotes an unavailable metric.

| Case | 1 | 2 | 3 | 4 | p | RSS p | Bytes p | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| project.wide | 8 / 12210144 / 4580 | 16 / 17397835 / 4712 | 32 / 27752519 / 5112 | 64 / 63305797 / 5468 | 0.780 | 0.088 | 0.855 | — |
| project.chain | 8 / 19238260 / 4276 | 16 / 34848189 / 4532 | 32 / 70812684 / 4628 | 64 / 120649886 / 5524 | 0.897 | 0.114 | 0.855 | — |
| project.diamond | 4 / 18238576 / 4744 | 8 / 24135693 / 4808 | 16 / 56116342 / 5416 | 32 / 114581093 / 7364 | 0.917 | 0.207 | 0.897 | — |
| project.warm | 8 / 1024519 / 4584 | 16 / 2130109 / 4732 | 32 / 3468932 / 5148 | 64 / 4338868 / 5596 | 0.695 | 0.098 | 0.855 | — |
| project.chain-warm | 16 / 2312165 / 4336 | 32 / 5927759 / 4744 | 64 / 12233148 / 5768 | 128 / 35160971 / 8548 | 1.283 | 0.322 | 0.920 | TIME |
| project.diamond-cut | 4 / 3637888 / 4748 | 8 / 4632361 / 5000 | 16 / 6980109 / 5636 | 32 / 18086896 / 7380 | 0.753 | 0.208 | 0.897 | — |
| project.opaque | 8 / 2473058 / 4536 | 16 / 2937760 / 4676 | 32 / 5644070 / 5016 | 64 / 7942123 / 5456 | 0.599 | 0.090 | 0.855 | — |
| project.signature | 8 / 11624900 / 4744 | 16 / 13663329 / 4892 | 32 / 24445786 / 5104 | 64 / 43933604 / 5608 | 0.659 | 0.079 | 0.854 | — |
| project.register | 8 / 2168418 / 4708 | 16 / 2610285 / 4848 | 32 / 4173538 / 5100 | 64 / 6341924 / 5604 | 0.532 | 0.083 | 0.851 | — |
| project.instance | 8 / 7729823 / 4640 | 16 / 16624055 / 4728 | 32 / 24274707 / 4992 | 64 / 42896000 / 5504 | 0.796 | 0.082 | 0.844 | — |
| context | 20 / 531773 / 4100 | 40 / 1633739 / 4248 | 80 / 5449886 / 5316 | 160 / — / — | — | — | — | PARTIAL |
| context.open | 20 / 5679 / 2568 | 40 / 10676 / 2708 | 80 / 20050 / 2628 | 160 / 38778 / 2652 | 0.922 | 0.010 | — | — |
| context.fit | 6 / 86040 / 4128 | 12 / 259362 / 4128 | 24 / 728501 / 4264 | 48 / 2174136 / 4616 | 1.547 | 0.053 | — | TIME |
| records | 4 / 46300 / 3976 | 8 / 109135 / 3908 | 12 / 198170 / 4132 | 16 / 342698 / 4020 | 1.420 | 0.018 | — | TIME |
| classes | 4 / 233383 / 4088 | 8 / 432423 / 4176 | 12 / 592656 / 4284 | 16 / 828112 / 4352 | 0.895 | 0.045 | — | — |
| search.hit | 4 / 4527 / 3860 | 8 / 6910 / 4000 | 16 / 10436 / 4028 | 32 / 19479 / 4060 | 0.691 | 0.023 | — | — |
| search.miss | 4 / 3385 / 4040 | 8 / 5238 / 3792 | 16 / 8633 / 3820 | 32 / 14982 / 3920 | 0.716 | -0.012 | — | — |
| superclass | 2 / 6079 / 3728 | 4 / 10666 / 4008 | 8 / 19720 / 4032 | 16 / 44086 / 4140 | 0.946 | 0.046 | — | — |
| unify | 4 / 15624 / 3736 | 8 / 26239 / 3796 | 16 / 41823 / 3752 | 32 / 70276 / 3896 | 0.718 | 0.016 | — | — |
| unify.rollback | 4 / 8844 / 3744 | 8 / 13721 / 3892 | 16 / 21413 / 4048 | 32 / 41252 / 4108 | 0.731 | 0.046 | — | — |
| mutual | 4 / 36495 / 3700 | 8 / 65158 / 3752 | 16 / 115875 / 4008 | 32 / 219301 / 4124 | 0.859 | 0.056 | — | — |
| indexed | 4 / 102745 / 3888 | 8 / 167954 / 4120 | 16 / 414998 / 4280 | 32 / 1376881 / 4564 | 1.254 | 0.075 | — | TIME |
| omega | 4 / 25745981 / 6520 | 8 / 35612202 / 6936 | 16 / 39482081 / 7852 | 32 / 76651556 / 11380 | 0.487 | 0.259 | — | — |
| ring | 1 / 47568838 / 5636 | 2 / 62580789 / 4920 ! | 4 / 6947521 / 4780 ! | 8 / 9265315 / 4648 ! | — | -0.088 | — | LIMIT |
| ring.sum | 1 / 9429552 / 4800 | 2 / 10709437 / 4804 | 4 / 14664896 / 5048 | 8 / 38502365 / 7016 | 0.654 | 0.171 | — | — |
| simp.local | 4 / 106572 / 4128 | 8 / 253112 / 4148 | 16 / 754651 / 4144 | 32 / 2512207 / 4476 | 1.525 | 0.035 | — | TIME |
| rw.local | 4 / 199982 / 4088 | 8 / 522319 / 4332 | 16 / 1552576 / 4388 | 32 / 8052911 / 4456 | 1.757 | 0.039 | — | TIME |
| simp.last | 8 / 73701 / 4016 | 16 / 124428 / 4332 | 32 / 184989 / 4328 | 64 / 311611 / 4292 | 0.681 | 0.029 | — | — |
| simp.miss | 8 / 40531 / 4004 | 16 / 86450 / 4200 | 32 / 163778 / 4164 | 64 / 272312 / 4268 | 0.917 | 0.026 | — | — |
| rw.last | 4 / 119050 / 4084 | 8 / 211860 / 4140 | 16 / 427866 / 4228 | 32 / 881112 / 4404 | 0.968 | 0.036 | — | — |
| rw.miss | 4 / 32579 / 4244 | 8 / 61522 / 4208 | 16 / 119320 / 4184 | 32 / 236868 / 4424 | 0.954 | 0.017 | — | — |
| linarith | 8 / 290990 / 4372 | 16 / 559716 / 4440 | 32 / 1123608 / 4680 | 64 / 2569563 / 5236 | 1.043 | 0.086 | — | — |
| calc | 8 / 555310 / 4376 | 16 / 1540388 / 4524 | 32 / 4699343 / 4652 | 64 / 16292255 / 5356 | 1.623 | 0.091 | — | TIME |
| calc.fit | 2 / 108274 / 4424 | 4 / 235727 / 4424 | 8 / 557894 / 4308 | 16 / 1652567 / 4528 | 1.304 | 0.006 | — | TIME |
| linarith.fit | 2 / 88824 / 4356 | 4 / 146021 / 4424 | 8 / 277820 / 4440 | 16 / 562029 / 4380 | 0.891 | 0.003 | — | — |
| calc.blocks | 8 / 554428 / 4308 | 16 / 1135467 / 4344 | 32 / 2318434 / 4432 | 64 / 4444519 / 4504 | 1.004 | 0.022 | — | — |
| linarith.blocks | 8 / 279663 / 4312 | 16 / 549651 / 4376 | 32 / 1081946 / 4492 | 64 / 2189439 / 4516 | 0.988 | 0.024 | — | — |
| live.bool | 1 / 1617314 / 5316 | 2 / 4240690 / 5784 | 4 / 25629378 / 7916 | 8 / 603212 / 5092 | -0.167 | 0.027 | — | — |
| live.lrat | 1 / 767540 / 5636 | 2 / 880471 / 5860 | 4 / 1078450 / 5736 | 8 / 1505475 / 5832 | 0.321 | 0.012 | — | — |
| live.cdcl | 1 / 4179758 / 7000 | 2 / 4195561 / 6708 | 4 / 5351158 / 6948 | 8 / 7112711 / 7380 | 0.265 | 0.028 | — | — |
| live.cutsat | 1 / 1548291 / 7664 | 2 / 1635652 / 7668 | 4 / 1515060 / 7780 | 8 / 1619839 / 7624 | 0.009 | -0.000 | — | — |
| live.search | 1 / 380174 / 5264 | 2 / 547788 / 5284 | 4 / 895243 / 5316 | 8 / 1783576 / 5236 | 0.740 | -0.001 | — | — |
| live.snapshot | 4 / 32980 / 4108 | 8 / 54402 / 4136 | 16 / 103346 / 4136 | 32 / 192231 / 4280 | 0.856 | 0.018 | — | — |
| live.prefix | 64 / 4664140 / 5776 | 128 / 4552842 / 5880 | 256 / 4250315 / 5832 | 512 / 4688987 / 5880 | -0.008 | 0.007 | — | — |
| dag/encode | 512 / 1083999 / 3944 | 1024 / 2608713 / 5336 | 2048 / 7339523 / 8420 | 4096 / 17304325 / 14464 | 1.348 | 0.628 | 1.000 | TIME |
| dag/k1 | 512 / 6489268 / 3332 | 1024 / 13468598 / 3972 | 2048 / 26627506 / 5664 | 4096 / 56070855 / 9092 | 1.032 | 0.486 | 1.000 | — |
| dag/arena | 512 / 3528072 / 2896 | 1024 / 7163486 / 3256 | 2048 / 14314123 / 4024 | 4096 / 28608346 / 5440 | 1.006 | 0.303 | 1.000 | — |
| dag/retain | 512 / 5798513 / 3124 | 1024 / 13444288 / 4380 | 2048 / 23294645 / 6304 | 4096 / 48742685 / 10220 | 1.001 | 0.566 | 1.000 | — |
| dag/store | 512 / 124308 / 3600 | 1024 / 250950 / 4584 | 2048 / 550021 / 6800 | 4096 / 1056807 / 11384 | 1.040 | 0.555 | 1.000 | — |
| literal/encode | 512 / 176206 / 2724 | 1024 / 404882 / 2864 | 2048 / 720339 / 3500 | 4096 / 1536271 / 4920 | 1.020 | 0.285 | 1.000 | — |
| literal/k1 | 512 / 511944 / 2740 | 1024 / 1037008 / 2752 | 2048 / 2222289 / 3148 | 4096 / 4159156 / 4448 | 1.017 | 0.229 | 1.000 | — |
| literal/arena | 512 / 189156 / 2700 | 1024 / 396970 / 2576 | 2048 / 791516 / 2928 | 4096 / 1743445 / 3112 | 1.061 | 0.080 | 1.000 | — |
| literal/retain | 512 / 368547 / 2780 | 1024 / 649101 / 2728 | 2048 / 1488439 / 3032 | 4096 / 3222630 / 3760 | 1.058 | 0.146 | 1.000 | — |
| literal/store | 512 / 44477 / 2832 | 1024 / 88914 / 3180 | 2048 / 177769 / 3484 | 4096 / 471723 / 5028 | 1.122 | 0.262 | 1.000 | — |
| num/encode | 158 / 980622 / 3272 | 316 / 2437804 / 4232 | 632 / 7506504 / 8340 | 1270 / 15513074 / 10396 | 1.354 | 0.597 | 1.018 | TIME |
| num/k1 | 158 / 48957699 / 3132 | 316 / 86779768 / 3852 | 632 / 624103754 / 5948 | 1270 / 1424102926 / 7608 | 1.740 | 0.446 | 1.018 | TIME |
| num/arena | 158 / 36116352 / 3472 | 316 / 74710119 / 4232 | 632 / 207562515 / 6988 | 1270 / 319106809 / 9572 | 1.088 | 0.510 | 1.018 | — |
| num/retain | 158 / 38620987 / 3296 | 316 / 73958362 / 4312 | 632 / 203024358 / 7200 | 1270 / 328573809 / 10056 | 1.070 | 0.556 | 1.018 | — |
| data/encode | 94 / 318011 / 2832 | 188 / 875403 / 3348 | 376 / 2525908 / 5564 | 757 / 4312207 / 6856 | 1.277 | 0.455 | 1.168 | TIME |
| data/k1 | 94 / 5012195 / 2692 | 188 / 48176769 / 3216 | 376 / 197496864 / 4160 | 757 / 366268708 / 5300 | 2.054 | 0.329 | 1.168 | TIME |
| data/arena | 94 / 3617657 / 2844 | 188 / 22681928 / 3384 | 376 / 75454573 / 4644 | 757 / 136726803 / 6196 | 1.740 | 0.382 | 1.168 | TIME |
| data/retain | 94 / 3909709 / 2868 | 188 / 22563930 / 3292 | 376 / 75834228 / 4668 | 757 / 141608410 / 6260 | 1.723 | 0.387 | 1.168 | TIME |
| core/encode | 65 / 190127 / 2844 | 130 / 371491 / 2868 | 260 / 893189 / 3480 | 520 / 3101277 / 5568 | 1.335 | 0.319 | 1.068 | TIME |
| core/k1 | 65 / 2060925 / 2624 | 130 / 4428593 / 2844 | 260 / 11155230 / 3296 | 520 / 244836117 / 4180 | 2.201 | 0.223 | 1.068 | TIME |
| core/arena | 65 / 2597365 / 2688 | 130 / 4690699 / 2868 | 260 / 11495973 / 2956 | 520 / 56851138 / 4668 | 1.465 | 0.243 | 1.068 | TIME |
| core/retain | 65 / 2637266 / 3024 | 130 / 5740636 / 2944 | 260 / 12134079 / 3080 | 520 / 62543296 / 4716 | 1.478 | 0.199 | 1.068 | TIME |
| tactic/encode | 54 / 150818 / 2640 | 108 / 474477 / 2864 | 216 / 833269 / 3472 | 433 / 4985714 / 4504 | 1.594 | 0.259 | 1.146 | TIME |
| tactic/k1 | 54 / 1874312 / 2580 | 108 / 10594241 / 2688 | 216 / 69135474 / 3436 | 433 / 106261064 / 4184 | 2.016 | 0.244 | 1.146 | TIME |
| tactic/arena | 54 / 2152512 / 2688 | 108 / 3547651 / 2800 | 216 / 21607281 / 3180 | 433 / 46919792 / 4708 | 1.593 | 0.261 | 1.146 | TIME |
| tactic/retain | 54 / 2258804 / 2960 | 108 / 4443525 / 2840 | 216 / 18461748 / 3396 | 433 / 39832813 / 4788 | 1.446 | 0.234 | 1.146 | TIME |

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
| project.wide | 891630.944 | 571.775 | 17832.618873 | 9432676056 | 2002816901 |
| project.chain | 1699294.169 | 571.775 | 33985.883380 | 9432676056 | 2002816901 |
| project.diamond | 1112437.796 | 581.165 | 22248.755922 | 9577864078 | 2045436893 |
| project.warm | 61110.817 | 571.775 | 1222.216338 | 9432676056 | 2002816901 |
| project.chain-warm | 260451.637 | 586.319 | 5209.032741 | 9654222222 | 2072148148 |
| project.diamond-cut | 175600.932 | 581.165 | 3512.018641 | 9577864078 | 2045436893 |
| project.opaque | 111860.887 | 571.775 | 2237.217746 | 9432676056 | 2002816901 |
| project.signature | 618783.155 | 571.901 | 12375.663099 | 9435211268 | 2002816901 |
| project.register | 89322.873 | 572.606 | 1786.457465 | 9432676056 | 2019436620 |
| project.instance | 595777.778 | 598.514 | 11915.555556 | 9987500000 | 1982777778 |

## Replay inputs and verified fuel totals

Each checker consumed the same wire for a given prefix. Entries are exact batch totals in size order. A nominal block counts as one wire declaration. Store sizes are for separately packed interface/body envelopes.

| Input | Declarations | Wire bytes | K1 fuel | Arena fuel | Retained arena fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| dag | 512 / 1024 / 2048 / 4096 | 75304 / 150568 / 301096 / 602152 | 164349 / 328701 / 657405 / 1314813 | 151550 / 303102 / 606206 / 1212414 | 116222 / 232446 / 464894 / 929790 |
| literal | 512 / 1024 / 2048 / 4096 | 22029 / 44045 / 88077 / 176141 | 9728 / 19456 / 38912 / 77824 | 9728 / 19456 / 38912 / 77824 | 7168 / 14336 / 28672 / 57344 |
| num | 158 / 316 / 632 / 1270 | 59490 / 117334 / 288755 / 465834 | 967292 / 1760151 / 12460858 / 30195293 | 412464 / 751989 / 2046632 / 3786030 | 412174 / 750893 / 2043828 / 3771180 |
| data | 94 / 188 / 376 / 757 | 22555 / 60455 / 147629 / 251011 | 90499 / 768672 / 3247978 / 6062412 | 44014 / 235715 / 775906 / 1425518 | 43968 / 235360 / 775071 / 1423873 |
| core | 65 / 130 / 260 / 520 | 17859 / 30503 / 65325 / 163557 | 35202 / 82169 / 218491 / 4253214 | 29994 / 55121 / 135099 / 548367 | 29984 / 55062 / 134921 / 547762 |
| tactic | 54 / 108 / 216 / 433 | 11299 / 22261 / 53997 / 119068 | 29591 / 59744 / 1151726 / 1757575 | 22005 / 42162 / 189960 / 475425 | 21999 / 42135 / 189803 / 474985 |

dag/store bytes — 133647 / 267279 / 534543 / 1069071.

literal/store bytes — 57368 / 114712 / 229400 / 458776.

## Replay scenarios for 20,000,000 declarations

For each largest replay-family batch of D declarations the constant-rate scenario multiplies exact batch totals by 20,000,000 / D. The last column instead multiplies measured seconds by (20,000,000 / D)^p. Rates and seconds are rounded for display, projected bytes and fuel to the nearest unit. The exact inputs are above. These are sensitivity calculations. Repeating a process baseline in the RSS column inflates it, and allocator reuse, corpus composition and kernel limits make a single 20M-declaration process a different experiment. In particular the default wire limit is 100,000 declarations per file. The power scenario for a heterogeneous prefix can be wildly misleading. No analogous declaration forecast is implied by doubling atoms or local binders.

| Case | ns/decl | B/decl | RSS B/decl | Fuel/decl | Linear s | Bytes | RSS bytes | Fuel | Power s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dag/encode | 4224.689 | 147.010 | 3616.000 | — | 84.493774 | 2940195312 | 72320000000 | — | 1626.979016 |
| dag/k1 | 13689.174 | 147.010 | 2273.000 | 320.999 | 273.783472 | 2940195312 | 45460000000 | 6419985352 | 358.280303 |
| dag/arena | 6984.459 | 147.010 | 1360.000 | 296.000 | 139.689189 | 2940195312 | 27200000000 | 5919990234 | 146.638002 |
| dag/retain | 11900.070 | 147.010 | 2555.000 | 227.000 | 238.001392 | 2940195312 | 51100000000 | 4539990234 | 239.481137 |
| dag/store | 258.010 | 261.004 | 2846.000 | — | 5.160190 | 5220073242 | 56920000000 | — | 7.218720 |
| literal/encode | 375.066 | 43.003 | 1230.000 | — | 7.501323 | 860063477 | 24600000000 | — | 8.916419 |
| literal/k1 | 1015.419 | 43.003 | 1112.000 | 19.000 | 20.308379 | 860063477 | 22240000000 | 380000000 | 23.389692 |
| literal/arena | 425.646 | 43.003 | 778.000 | 19.000 | 8.512915 | 860063477 | 15560000000 | 380000000 | 14.273196 |
| literal/retain | 786.775 | 43.003 | 940.000 | 14.000 | 15.735498 | 860063477 | 18800000000 | 280000000 | 25.801762 |
| literal/store | 115.167 | 112.006 | 1257.000 | — | 2.303335 | 2240117188 | 25140000000 | — | 6.491653 |
| num/encode | 12215.019 | 366.798 | 8382.287 | — | 244.300378 | 7335968504 | 167645732283 | — | 7507.526446 |
| num/k1 | 1121340.887 | 366.798 | 6134.324 | 23775.821 | 22426.817732 | 7335968504 | 122686488189 | 475516425197 | 28526548.016175 |
| num/arena | 251265.204 | 366.798 | 7717.896 | 2981.126 | 5025.304079 | 7335968504 | 154357921260 | 59622519685 | 11756.815610 |
| num/retain | 258719.535 | 366.798 | 8108.145 | 2969.433 | 5174.390693 | 7335968504 | 162162897638 | 59388661417 | 10173.026581 |
| data/encode | 5696.443 | 331.587 | 9274.166 | — | 113.928851 | 6631730515 | 185483328930 | — | 1915.685570 |
| data/k1 | 483842.415 | 331.587 | 7169.353 | 8008.470 | 9676.848296 | 6631730515 | 143387054161 | 160169405548 | 442649483.122437 |
| data/arena | 180616.649 | 331.587 | 8381.379 | 1883.115 | 3612.332972 | 6631730515 | 167627582563 | 37662298547 | 6732721.495969 |
| data/retain | 187065.271 | 331.587 | 8467.952 | 1880.942 | 3741.305416 | 6631730515 | 169359048877 | 37618837517 | 5875203.426587 |
| core/encode | 5963.994 | 314.533 | 10964.677 | — | 119.279885 | 6290653846 | 219293538462 | — | 4093.995726 |
| core/k1 | 470838.687 | 314.533 | 8231.385 | 8179.258 | 9416.773731 | 6290653846 | 164627692308 | 163585153846 | 3023377675.032145 |
| core/arena | 109329.112 | 314.533 | 9192.369 | 1054.552 | 2186.582231 | 6290653846 | 183847384615 | 21091038462 | 296179.741240 |
| core/retain | 120275.569 | 314.533 | 9286.892 | 1053.388 | 2405.511385 | 6290653846 | 185737846154 | 21067769231 | 375169.035688 |
| tactic/encode | 11514.351 | 274.984 | 10651.492 | — | 230.287021 | 5499676674 | 213029838337 | — | 135783.524378 |
| tactic/k1 | 245406.614 | 274.984 | 9894.725 | 4059.065 | 4908.132286 | 5499676674 | 197894503464 | 81181293303 | 268456448.013814 |
| tactic/arena | 108359.797 | 274.984 | 11133.931 | 1097.979 | 2167.195935 | 5499676674 | 222678614319 | 21959584296 | 1262590.849181 |
| tactic/retain | 91992.640 | 274.984 | 11323.122 | 1096.963 | 1839.852794 | 5499676674 | 226462448037 | 21939260970 | 221587.888227 |
