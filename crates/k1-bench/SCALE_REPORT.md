# Heather K1 scaling toward 20 million declarations

**JG on `cb8ce340a` recovered 73/74 curves and 292/296 points.** Both suite commands stopped at `live.cutsat`. The individual release workers measured all 16 C0 points and all four sizes each for context, calc and linarith. Of the 292 returned points, 288 completed without a checker limit. The 71 time fits yielded 33 TIME flags. There were also 2 RSS flags, 4 BYTES flags and 2 LIMIT curves. Tests recorded **844 passed, 3 failed and 18 ignored**. Clippy passed.

**Data replay had the steepest time curve** (reference K1 p = 2.143). At 1,598 declarations the reference checker took 9.445 s and the arena took 1.228 s. The data batch more than doubled from IN. Full C0 was the slowest arena batch at 5.178 s for 1,237 declarations.

## K1 verification

The supplied commands select **15 distinct packages** (14 together plus corpus). The workspace contains 13 `k1*` packages and two v2 packages. No sixteenth package was specified. The initial four-thread commands stopped at `cutsat` (147 passed, 1 failed, 2 ignored) and `wave7` (37 passed, 1 failed, 7 ignored). The table counts the warm `--no-fail-fast` rerun of all 14 packages once, plus the original corpus run and the two skipped targets run with `cargo test --no-fail-fast -p heather-k1-corpus --test wave8 --test wave9 -- --test-threads=4`. It includes doctests, including both omega groups. Initial builds recompiled the selected packages. The master status script had no last verified green commit or age on record.

| Package | Passed | Failed | Ignored |
| --- | ---: | ---: | ---: |
| `heather-elab-v2-arena` | 228 | 1 | 2 |
| `heather-k1` | 55 | 0 | 0 |
| `heather-k1-arena` | 67 | 0 | 1 |
| `heather-k1-bench` | 11 | 0 | 0 |
| `heather-k1-cli` | 29 | 0 | 0 |
| `heather-k1-codegen` | 68 | 0 | 3 |
| `heather-k1-derive` | 22 | 0 | 0 |
| `heather-k1-k0-check` | 43 | 0 | 0 |
| `heather-k1-modules` | 47 | 0 | 0 |
| `heather-k1-omega` | 82 | 0 | 1 |
| `heather-k1-owned` | 16 | 0 | 0 |
| `heather-k1-store` | 6 | 0 | 0 |
| `heather-k1-tactics` | 47 | 0 | 1 |
| `heather-syntax-v2` | 85 | 0 | 1 |
| 14-package subtotal | 806 | 1 | 9 |
| `heather-k1-corpus` | 38 | 2 | 9 |
| **Total** | 844 | 3 | 18 |

All-target Clippy passed for the same 15 packages with `--no-deps` and `-D warnings`. Cargo emitted a dependency warning for deprecated `fetch_update` in `crates/core-kernel/src/check.rs:1379`. The dependency was outside the lint selection.

## 🔴 ALSO FAILING ON MASTER

Three tests failed on unmodified `cb8ce340a` with GCC 14.2.0.

| Test | Location under crates/ | Observed failure |
| --- | --- | --- |
| `cutsat` | `elab-v2-arena/tests/live.rs:196` | Both runs reported “unknown primitive or wrong arity” at `add_swap_middle` (span 41740–41755). |
| `wave7` | `k1-corpus/tests/wave7.rs:99` | `termination.hthr` produced 102 declarations, expected 100. The 215-root entry passed. |
| `wave8` | `k1-corpus/tests/wave8.rs:137` | `termination.hthr` produced 106 declarations, expected 104. The 213-root entry passed. |

Of the six IZ failures, `scale::cases::generated_inputs`, `full_c0`, `wave9` and `wave10` passed. The other two moved past the original entry assertions. All six full corpus tests passed, including 25 opaque edit checks in C0.

Both `cargo run --release -p heather-k1-bench -- --scale-suite` and the same command with `--json` exited 101 at `live.cutsat N=1` before emitting curves. The terminal attempt took 53.637 s including a 15.02 s release build. The warm JSON attempt took 36.251 s. Individual workers also failed at N = 1, 2, 4 and 8 in `crates/k1-bench/src/scale/live.rs:45`.

The test and benchmark both omit `ring.hthr` when loading the CutSat sources. In `crates/k1-corpus/full/tactic_engines/`, `cutsat_cert.hthr` imports ring and calls `add_swap_middle` at line 1002. The theorem is defined in `ring.hthr:812`. Check the fixture import order before retrying the suite. The full tactic engines corpus test passed.

## Before (IN) → After (JG @ `cb8ce340a`)

IN comes from report `03a361a0a` on `32d2b1270`. Compare the largest shared successful N for source cases and the full batch for each replay. IN/JG above 1 means JG took less time. Each p uses its own four sizes. Hardware differs (IN used an AMD EPYC 9V74), and changes in batch size or proof mix affect the comparison.

| Curve | IN p | JG p | N (IN → JG) | IN ms | JG ms | IN/JG |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| live.bool | 3.015 | -0.111 | 8 | 1,060.522 | 1.377 | 770.15× |
| context | — | — | 40 | 1.699 | 2.696 | 0.63× |
| calc | — | 1.913 | 16 | 4.607 | 5.773 | 0.80× |
| linarith | — | 1.431 | 16 | 3.827 | 1.296 | 2.95× |
| calc.fit | 1.684 | 1.638 | 16 | 4.552 | 4.744 | 0.96× |
| linarith.fit | 1.668 | 1.189 | 16 | 3.490 | 2.183 | 1.60× |
| dag/arena | 1.065 | 1.325 | 4096 | 29.706 | 65.439 | 0.45× |
| literal/arena | 0.972 | 0.953 | 4096 | 1.524 | 2.047 | 0.74× |
| c0/arena | 1.066 | 1.677 | 933 → 1237 | 1,016.585 | 5,177.631 | 0.20× |
| num/arena | 1.576 | 1.272 | 1268 → 1489 | 1,087.230 | 802.095 | 1.36× |
| data/arena | 2.001 | 1.750 | 755 → 1598 | 332.603 | 1,228.299 | 0.27× |
| core/arena | 2.111 | 1.215 | 518 → 520 | 187.692 | 89.626 | 2.09× |
| tactic/arena | 2.163 | 1.102 | 433 | 88.078 | 48.949 | 1.80× |
| c0/encode | 1.242 | 1.269 | 933 → 1237 | 14.528 | 30.592 | 0.47× |
| c0/k1 | 1.203 | 1.508 | 933 → 1237 | 1,221.771 | 7,934.506 | 0.15× |
| c0/retain | 0.942 | 1.815 | 933 → 1237 | 631.565 | 6,339.585 | 0.10× |

IN hit limits for calc and linarith at both 32 and 64 steps. JG checked 64 in 52.810 ms and 8.961 ms respectively. Context checked 80 binders in 17.920 ms and hit the depth limit at 160. Ring hit its budget at N = 2, 4 and 8. The eight-atom boolean case took 1.377 ms after 68.887 ms at four atoms. The change of strategy above four atoms makes the fitted slope a poor predictor for larger formulas.

## Ten steepest completed time curves

Ranked by unrounded JG p. Each row has four successful points. The last two columns describe the largest input. A high exponent can reflect a harder mix of proofs at larger sizes.

| Rank | Curve | IN p | JG p | Last N | Last ms | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | data/k1 | 2.070 | 2.143 | 1598 | 9,445.441 | 13180 |
| 2 | simp.local | 1.465 | 2.028 | 32 | 9.987 | 4344 |
| 3 | num/k1 | 1.789 | 2.025 | 1489 | 4,998.294 | 8864 |
| 4 | tactic/k1 | 2.186 | 1.919 | 433 | 194.185 | 4204 |
| 5 | calc | — | 1.913 | 64 | 52.810 | 5240 |
| 6 | c0/retain | 0.942 | 1.815 | 1237 | 6,339.585 | 179196 |
| 7 | core/k1 | 1.928 | 1.802 | 520 | 417.311 | 4128 |
| 8 | rw.local | 1.587 | 1.784 | 32 | 15.854 | 4576 |
| 9 | tactic/encode | 1.223 | 1.775 | 433 | 5.362 | 4332 |
| 10 | data/arena | 2.001 | 1.750 | 1598 | 1,228.299 | 16668 |

## mathlib4 × 100 · 20 million declarations

These scenarios scale the final arena batch to 20 million declarations. Linear holds cost per declaration fixed. Power extends the four-point exponent far beyond the measured range. Neither measures mathlib4 itself. See the project and replay tables below for storage, memory and fuel.

| Arena batch | IN linear s | JG linear s | JG power s |
| --- | ---: | ---: | ---: |
| dag/arena | 145.0 | 319.5 | 5,035.9 |
| literal/arena | 7.4 | 10.0 | 6.7 |
| c0/arena | 21,791.7 | 83,712.7 | 59,153,711.7 |
| num/arena | 17,148.7 | 10,773.6 | 143,523.7 |
| data/arena | 8,810.7 | 15,372.9 | 18,133,211.8 |
| core/arena | 7,246.8 | 3,447.2 | 33,294.4 |
| tactic/arena | 4,068.3 | 2,260.9 | 6,795.1 |

At the final measured rates, the C0 arena scenario takes about 23.3 hours versus 5.3 minutes for the synthetic DAG. Even among real batches, proof mix matters. From 616 to 1,237 C0 declarations, arena fuel rose from 5,204,242 to 37,738,835 and peak RSS from 12,356 to 137,748 KiB. Profile the final 621 declarations before using this slope to predict larger batches. Both RSS flags came from C0 (arena and retain). All four BYTES flags reflect the same data wire prefixes.

## What ran

The VM used an Intel Xeon Platinum 8573C, a four-CPU quota, 16 GiB of memory, Linux 6.18.64, rustc 1.100.1 and GCC 14.2.0. The two initial test commands, Clippy, terminal suite and JSON suite ran in that order. The two suite attempts used the default grid. All follow-up tests finished before recovery began.

To reproduce the partial results, run `target/release/heather-k1-bench --scale-point CASE N DIR` serially for each cell below with a shared scratch directory. Use the unmodified release binary and the default grids in `src/scale.rs` and `src/scale/cases.rs`. Before each replay family, run `prepare.FAMILY` with N = 4096 for dag and literal or 1 otherwise. After all timings, use four workers to run `fuel.FAMILY/OP` for each prefix of k1, arena and retain. The recovery pass took 13m08.245s including all 84 fuel measurements. The tables use only this recovery pass and apply the suite’s slope and flag rules to the worker output.

Each point has its own process. Wall time excludes generation and parsing for source cases, includes module parsing and filesystem work for project builds, and includes checking and dropping replay results. After one warmup the median uses five samples, or three for warmups of at least 50 ms. Worker VmHWM includes setup, allocator retention and all repetitions. Wire preparation and fuel checks run in separate processes. Fuel is the minimum accepting shared replay budget. Binary search treats only Fuel as exhaustion. Expensive corpus points first test a previous boundary and its predecessor, falling back to search on any change. Checker fuel units differ.

Fit p by least squares on all four pairs of natural logs using actual N. TIME flags p > 1.25, BYTES uses the same threshold for stored bytes, and RSS flags a slope above 1.25, a peak of at least 1 GiB or a greater than threefold adjacent jump. LIMIT suppresses the time fit for mixed successes and resource failures. A slope on four inputs is a screening statistic. A change of proof strategy can make one exponent a poor summary.

- **Projects** have one shared class and operator instance, N siblings or N layers of width one or three, and a join. Each unit registers a row. Cold builds start with an empty project cache, with no OS cache flush. Warm builds and edits start from newly seeded caches. Edits change an opaque theorem body, an axiom type, a registration or a competing instance. Diamond cutoff edits the shared opaque theorem.
- **Elaboration** measures a shadowed let and equality rewrite chain among N binders, a direct arena check of N open domains, nested dependent record projection and η, and two-parent class diamonds. Instance tests exercise same-head candidates with a failing premise, missing queries and a chain of prerequisite dictionaries. Unification nests a delayed F(0) constraint solved under a lambda and separately rolls back flexible candidates with different missing premises. Mutual blocks have two families with N cross-recursive constructors each plus a leaf. Indexed matches have two scrutinees and N² arms, so even linear work per arm can flag.
- **Tactics** use N noise binders, floor(N/4)+1 inequalities and predecessor lowered to truncated subtraction for omega. Ring reverses N+1 variables in a square, then a cube at N ≥ 4. The sum control is degree one. Local simp scans for the last rule and local rw composes N rewrites. Global rules are registered and named explicitly. Misses leave a false endpoint. Calc and linarith use adjacent local bounds. Fit rows use 2, 4, 8 and 16 steps. Blocks measure N/8 separate eight-step proofs.
- **Live** uses checked Heather programs through TacRunner. Boolean conjunctions grow by atom count. LRAT and CDCL add redundant clauses and locals to a contradiction, CutSat grows context around a fixed certificate and search tries N wrong candidates before success. Snapshot uses a separate live TacHost producer with nested marks and reverse restores. Prefix measures a fixed two-atom proof after warming a module with N extra definitions. These are end-to-end theorem extensions, including bridge and final checks.
- **Replay** compares encoding, reference replay, arena replay and interned Arena::from_wire (retain). Synthetic proofs link dependent identity types through twelve nested applications per declaration or prove reflexivity near u64::MAX. Store opens packed data and reads all bodies. Real batches use dependency-ordered wire prefixes starting at floor(D/8), ending at the complete corpus. Core uses when.hthr, the others entry.hthr. Changing proof mix can dominate a corpus slope. Compare fuel per declaration and synthetic controls before attributing growth to the size of the checked environment.

## Four-point measurements

Cells show **N / median ns / peak KiB**. A trailing ! marks a measured checker limit. A dash indicates an unavailable metric or no flag. BLOCKED means the worker exited without a measurement.

| Case | 1 | 2 | 3 | 4 | p | RSS p | Bytes p | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| project.wide | 8 / 35097815 / 4700 | 16 / 50343247 / 4780 | 32 / 97004487 / 4980 | 64 / 132437802 / 5400 | 0.669 | 0.066 | 0.855 | — |
| project.chain | 8 / 43981538 / 4336 | 16 / 63404623 / 4424 | 32 / 141933442 / 4688 | 64 / 341322475 / 5712 | 1.003 | 0.128 | 0.855 | — |
| project.diamond | 4 / 46085073 / 4516 | 8 / 86410408 / 4784 | 16 / 156910838 / 5592 | 32 / 320145999 / 7548 | 0.925 | 0.245 | 0.897 | — |
| project.warm | 8 / 3005045 / 4696 | 16 / 4371162 / 4652 | 32 / 7453524 / 5172 | 64 / 14295014 / 5428 | 0.752 | 0.078 | 0.855 | — |
| project.chain-warm | 16 / 5865479 / 4460 | 32 / 10758089 / 4684 | 64 / 48539050 / 5784 | 128 / 129244461 / 8648 | 1.556 | 0.317 | 0.920 | TIME |
| project.diamond-cut | 4 / 13509123 / 4728 | 8 / 19738879 / 4884 | 16 / 35722024 / 5540 | 32 / 44100574 / 7416 | 0.598 | 0.213 | 0.897 | — |
| project.opaque | 8 / 6812162 / 4652 | 16 / 10473878 / 4700 | 32 / 21338671 / 5160 | 64 / 28700851 / 5636 | 0.725 | 0.097 | 0.855 | — |
| project.signature | 8 / 26698348 / 4552 | 16 / 45098607 / 4896 | 32 / 79863266 / 4876 | 64 / 185760959 / 5600 | 0.922 | 0.089 | 0.854 | — |
| project.register | 8 / 7861373 / 4572 | 16 / 12557576 / 4648 | 32 / 9440245 / 5140 | 64 / 43182931 / 5576 | 0.696 | 0.100 | 0.851 | — |
| project.instance | 8 / 49750405 / 4716 | 16 / 112128309 / 4772 | 32 / 191642129 / 5152 | 64 / 380199250 / 5456 | 0.958 | 0.074 | 0.844 | — |
| context | 20 / 1507569 / 4036 | 40 / 2696494 / 4112 | 80 / 17920374 / 5180 | 160 / 213822 / 3956 ! | — | 0.025 | — | LIMIT |
| context.open | 20 / 5540 / 2768 | 40 / 10135 / 2548 | 80 / 19255 / 2772 | 160 / 36223 / 2708 | 0.905 | 0.003 | — | — |
| context.fit | 6 / 408853 / 3872 | 12 / 1008511 / 4124 | 24 / 2803082 / 4328 | 48 / 4834856 / 4352 | 1.217 | 0.058 | — | — |
| records | 4 / 50507 / 3848 | 8 / 120481 / 3964 | 12 / 290823 / 4008 | 16 / 395352 / 4068 | 1.533 | 0.039 | — | TIME |
| classes | 4 / 300409 / 3892 | 8 / 574322 / 4056 | 12 / 990044 / 4212 | 16 / 2289683 / 4288 | 1.382 | 0.071 | — | TIME |
| search.hit | 4 / 6250 / 3916 | 8 / 15756 / 3936 | 16 / 13084 / 3896 | 32 / 21400 / 3740 | 0.506 | -0.021 | — | — |
| search.miss | 4 / 3664 / 3708 | 8 / 7077 / 3724 | 16 / 9451 / 3756 | 32 / 18419 / 3980 | 0.741 | 0.032 | — | — |
| superclass | 2 / 6945 / 3652 | 4 / 12095 / 3684 | 8 / 22646 / 3964 | 16 / 55226 / 4076 | 0.988 | 0.058 | — | — |
| unify | 4 / 16224 / 3600 | 8 / 57680 / 3924 | 16 / 44357 / 3816 | 32 / 74024 / 3828 | 0.619 | 0.023 | — | — |
| unify.rollback | 4 / 10197 / 3932 | 8 / 16662 / 3888 | 16 / 26088 / 3724 | 32 / 48484 / 3788 | 0.739 | -0.022 | — | — |
| mutual | 4 / 43324 / 3572 | 8 / 85097 / 3628 | 16 / 129739 / 3752 | 32 / 449294 / 3916 | 1.073 | 0.045 | — | — |
| indexed | 4 / 173645 / 4012 | 8 / 202457 / 3940 | 16 / 1523700 / 4212 | 32 / 4996281 / 4496 | 1.745 | 0.059 | — | TIME |
| omega | 4 / 73852956 / 6384 | 8 / 102918810 / 6672 | 16 / 135294540 / 7840 | 32 / 182131820 / 11244 | 0.430 | 0.268 | — | — |
| ring | 1 / 106729593 / 5272 | 2 / 186353969 / 4848 ! | 4 / 21524793 / 4804 ! | 8 / 26035863 / 4716 ! | — | -0.050 | — | LIMIT |
| ring.sum | 1 / 22649301 / 4604 | 2 / 33533145 / 4560 | 4 / 42186867 / 5136 | 8 / 135024257 / 6956 | 0.806 | 0.196 | — | — |
| simp.local | 4 / 158269 / 3860 | 8 / 437933 / 3884 | 16 / 2219730 / 4204 | 32 / 9987371 / 4344 | 2.028 | 0.063 | — | TIME |
| rw.local | 4 / 310244 / 4152 | 8 / 4227079 / 4004 | 16 / 7407689 / 4252 | 32 / 15854434 / 4576 | 1.784 | 0.051 | — | TIME |
| simp.last | 8 / 105508 / 4144 | 16 / 177976 / 4268 | 32 / 268967 / 4136 | 64 / 1648927 / 4220 | 1.249 | 0.003 | — | — |
| simp.miss | 8 / 56956 / 4192 | 16 / 104792 / 4132 | 32 / 233425 / 4100 | 64 / 1032801 / 4200 | 1.370 | -0.000 | — | TIME |
| rw.last | 4 / 599734 / 4084 | 8 / 315538 / 4324 | 16 / 2018574 / 4356 | 32 / 3705605 / 4468 | 1.056 | 0.040 | — | — |
| rw.miss | 4 / 49514 / 3984 | 8 / 95350 / 4208 | 16 / 184834 / 4308 | 32 / 569245 / 4360 | 1.152 | 0.042 | — | — |
| linarith | 8 / 449421 / 4308 | 16 / 1296009 / 4436 | 32 / 3317799 / 4552 | 64 / 8961035 / 5236 | 1.431 | 0.088 | — | TIME |
| calc | 8 / 867949 / 4304 | 16 / 5773018 / 4460 | 32 / 14706175 / 4712 | 64 / 52810101 / 5240 | 1.913 | 0.093 | — | TIME |
| calc.fit | 2 / 175159 / 4164 | 4 / 877857 / 4292 | 8 / 3775152 / 4236 | 16 / 4743826 / 4520 | 1.638 | 0.034 | — | TIME |
| linarith.fit | 2 / 135587 / 4288 | 4 / 584631 / 4292 | 8 / 530859 / 4308 | 16 / 2183107 / 4440 | 1.189 | 0.016 | — | — |
| calc.blocks | 8 / 1208122 / 4180 | 16 / 1977115 / 4412 | 32 / 8566617 / 4364 | 64 / 11707761 / 4504 | 1.195 | 0.031 | — | — |
| linarith.blocks | 8 / 718583 / 4364 | 16 / 1269723 / 4372 | 32 / 6183770 / 4296 | 64 / 8776788 / 4576 | 1.312 | 0.018 | — | TIME |
| live.bool | 1 / 3109499 / 5104 | 2 / 12927817 / 5748 | 4 / 68887383 / 7748 | 8 / 1377029 / 5092 | -0.111 | 0.042 | — | — |
| live.lrat | 1 / 1818961 / 5720 | 2 / 1458970 / 5676 | 4 / 1537739 / 5736 | 8 / 5230234 / 5608 | 0.465 | -0.007 | — | — |
| live.cdcl | 1 / 11778125 / 7064 | 2 / 13814093 / 7048 | 4 / 11156404 / 6784 | 8 / 13426822 / 7220 | 0.026 | 0.004 | — | — |
| live.cutsat | 1 / — / — | 2 / — / — | 4 / — / — | 8 / — / — | — | — | — | BLOCKED |
| live.search | 1 / 478543 / 5156 | 2 / 2419768 / 5272 | 4 / 1161083 / 5320 | 8 / 5155807 / 5320 | 0.923 | 0.015 | — | — |
| live.snapshot | 4 / 41260 / 4104 | 8 / 70548 / 3876 | 16 / 146437 / 4196 | 32 / 789046 / 3960 | 1.383 | -0.004 | — | TIME |
| live.prefix | 64 / 7656480 / 5768 | 128 / 6509534 / 5660 | 256 / 15872346 / 5848 | 512 / 6625644 / 5836 | 0.066 | 0.010 | — | — |
| dag/encode | 512 / 2026241 / 3880 | 1024 / 7493690 / 5332 | 2048 / 17904874 / 8172 | 4096 / 49995712 / 14452 | 1.513 | 0.631 | 1.000 | TIME |
| dag/k1 | 512 / 18126914 / 3260 | 1024 / 43546251 / 3836 | 2048 / 60038030 / 5584 | 4096 / 147691405 / 9104 | 0.954 | 0.499 | 1.000 | — |
| dag/arena | 512 / 3573266 / 2892 | 1024 / 17625112 / 3184 | 2048 / 27889378 / 3908 | 4096 / 65439362 / 4892 | 1.325 | 0.257 | 1.000 | TIME |
| dag/retain | 512 / 10867940 / 3196 | 1024 / 30975205 / 4212 | 2048 / 40448140 / 6328 | 4096 / 98533602 / 10352 | 0.993 | 0.567 | 1.000 | — |
| dag/store | 512 / 153049 / 3524 | 1024 / 1139795 / 4464 | 2048 / 990278 / 6656 | 4096 / 1877120 / 11192 | 1.065 | 0.558 | 1.000 | — |
| literal/encode | 512 / 216168 / 2724 | 1024 / 417087 / 2968 | 2048 / 2108539 / 3496 | 4096 / 7081084 / 4748 | 1.744 | 0.264 | 1.000 | TIME |
| literal/k1 | 512 / 927994 / 2608 | 1024 / 5833184 / 2684 | 2048 / 7344926 / 3148 | 4096 / 7533629 / 4444 | 0.940 | 0.254 | 1.000 | — |
| literal/arena | 512 / 208105 / 2636 | 1024 / 1348939 / 2712 | 2048 / 1046500 / 2920 | 4096 / 2047254 / 2992 | 0.953 | 0.065 | 1.000 | — |
| literal/retain | 512 / 505595 / 2716 | 1024 / 677708 / 2720 | 2048 / 2229824 / 2928 | 4096 / 4027162 / 3708 | 1.070 | 0.145 | 1.000 | — |
| literal/store | 512 / 54281 / 2760 | 1024 / 108504 / 3116 | 2048 / 321069 / 3596 | 4096 / 475450 / 5100 | 1.096 | 0.286 | 1.000 | — |
| c0/encode | 154 / 1395762 / 3872 | 308 / 28152118 / 8480 | 616 / 18003894 / 13896 | 1237 / 30592190 / 16768 | 1.269 | 0.704 | 1.139 | TIME |
| c0/k1 | 154 / 252033757 / 3576 | 308 / 1585759744 / 6348 | 616 / 1789810232 / 8840 | 1237 / 7934506412 / 12388 | 1.508 | 0.584 | 1.139 | TIME |
| c0/arena | 154 / 125827029 / 4692 | 308 / 500687047 / 9452 | 616 / 817368420 / 12356 | 1237 / 5177630692 / 137748 | 1.677 | 1.500 | 1.139 | TIME+RSS |
| c0/retain | 154 / 106232940 / 4736 | 308 / 454203555 / 9892 | 616 / 634854574 / 12464 | 1237 / 6339585347 / 179196 | 1.815 | 1.604 | 1.139 | TIME+RSS |
| num/encode | 186 / 1398090 / 3228 | 372 / 3759102 / 5512 | 744 / 17060253 / 8504 | 1489 / 39089362 / 13988 | 1.659 | 0.697 | 1.036 | TIME |
| num/k1 | 186 / 81470271 / 3280 | 372 / 225893125 / 4296 | 744 / 1228146818 / 6468 | 1489 / 4998294280 / 8864 | 2.025 | 0.489 | 1.036 | TIME |
| num/arena | 186 / 53529342 / 3396 | 372 / 133070860 / 4672 | 744 / 268274839 / 6784 | 1489 / 802094681 / 11824 | 1.272 | 0.594 | 1.036 | TIME |
| num/retain | 186 / 54361476 / 3544 | 372 / 149171123 / 4916 | 744 / 302128645 / 7288 | 1489 / 875225311 / 11756 | 1.304 | 0.576 | 1.036 | TIME |
| data/encode | 199 / 1840026 / 3180 | 398 / 3860900 / 5544 | 796 / 15481657 / 10088 | 1598 / 29131818 / 18508 | 1.393 | 0.847 | 1.281 | TIME+BYTES |
| data/k1 | 199 / 90701241 / 3196 | 398 / 570301403 / 4364 | 796 / 1455928081 / 7356 | 1598 / 9445441453 / 13180 | 2.143 | 0.688 | 1.281 | TIME+BYTES |
| data/arena | 199 / 33446186 / 3420 | 398 / 121193035 / 4612 | 796 / 462027717 / 9532 | 1598 / 1228298621 / 16668 | 1.750 | 0.789 | 1.281 | TIME+BYTES |
| data/retain | 199 / 61173629 / 3228 | 398 / 164370793 / 4972 | 796 / 492884491 / 9872 | 1598 / 1045040154 / 17732 | 1.384 | 0.835 | 1.281 | TIME+BYTES |
| core/encode | 65 / 244802 / 2712 | 130 / 456119 / 2860 | 260 / 2060266 / 3460 | 520 / 7545468 / 5520 | 1.701 | 0.335 | 1.068 | TIME |
| core/k1 | 65 / 8063452 / 2556 | 130 / 18355005 / 2780 | 260 / 35307834 / 3176 | 520 / 417310766 / 4128 | 1.802 | 0.227 | 1.068 | TIME |
| core/arena | 65 / 7320343 / 2816 | 130 / 10398615 / 2720 | 260 / 25716247 / 2884 | 520 / 89626178 / 4868 | 1.215 | 0.245 | 1.068 | — |
| core/retain | 65 / 3273703 / 2756 | 130 / 9930431 / 2808 | 260 / 28796465 / 2972 | 520 / 72954582 / 4840 | 1.497 | 0.252 | 1.068 | TIME |
| tactic/encode | 54 / 173342 / 2568 | 108 / 409445 / 2928 | 216 / 3099631 / 3252 | 433 / 5361738 / 4332 | 1.775 | 0.241 | 1.146 | TIME |
| tactic/k1 | 54 / 6868339 / 2576 | 108 / 6416473 / 2760 | 216 / 171994663 / 3424 | 433 / 194184625 / 4204 | 1.919 | 0.243 | 1.146 | TIME |
| tactic/arena | 54 / 6268715 / 2616 | 108 / 9656526 / 2860 | 216 / 42631716 / 3380 | 433 / 48948951 / 4664 | 1.102 | 0.274 | 1.146 | — |
| tactic/retain | 54 / 3250213 / 2816 | 108 / 11004886 / 2896 | 216 / 38766772 / 3304 | 433 / 53368896 / 4860 | 1.391 | 0.255 | 1.146 | TIME |

Live snapshot node counts in size order were 16 / 28 / 52 / 100.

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
| project.wide | 1865321.155 | 571.775 | 37306.423099 | 9432676056 | 2002816901 |
| project.chain | 4807358.803 | 571.775 | 96147.176056 | 9432676056 | 2002816901 |
| project.diamond | 3108213.583 | 581.165 | 62164.271650 | 9577864078 | 2045436893 |
| project.warm | 201338.225 | 571.775 | 4026.764507 | 9432676056 | 2002816901 |
| project.chain-warm | 957366.378 | 586.319 | 19147.327556 | 9654222222 | 2072148148 |
| project.diamond-cut | 428160.913 | 581.165 | 8563.218252 | 9577864078 | 2045436893 |
| project.opaque | 404237.338 | 571.775 | 8084.746761 | 9432676056 | 2002816901 |
| project.signature | 2616351.535 | 571.901 | 52327.030704 | 9435211268 | 2002816901 |
| project.register | 608210.296 | 572.606 | 12164.205915 | 9432676056 | 2019436620 |
| project.instance | 5280545.139 | 598.514 | 105610.902778 | 9987500000 | 1982777778 |

## Replay inputs and verified fuel totals

Each checker consumed the same wire for a given prefix. Entries are exact batch totals in size order. A nominal block counts as one wire declaration. Store sizes are for separately packed interface/body envelopes.

| Input | Declarations | Wire bytes | K1 fuel | Arena fuel | Retained arena fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| dag | 512 / 1024 / 2048 / 4096 | 75304 / 150568 / 301096 / 602152 | 164349 / 328701 / 657405 / 1314813 | 151550 / 303102 / 606206 / 1212414 | 116222 / 232446 / 464894 / 929790 |
| literal | 512 / 1024 / 2048 / 4096 | 22029 / 44045 / 88077 / 176141 | 9728 / 19456 / 38912 / 77824 | 9728 / 19456 / 38912 / 77824 | 7168 / 14336 / 28672 / 57344 |
| c0 | 154 / 308 / 616 / 1237 | 73058 / 310935 / 548728 / 844263 | 1984170 / 12481460 / 20324842 / 80059225 | 1119261 / 3734504 / 5204242 / 37738835 | 842107 / 3227918 / 4553739 / 37012027 |
| num | 186 / 372 / 744 / 1489 | 64675 / 169917 / 324309 / 571547 | 992156 / 2710295 / 12891150 / 51810682 | 424702 / 1087131 / 2250195 / 6070538 | 424358 / 1085784 / 2246636 / 6039320 |
| data | 199 / 398 / 796 / 1598 | 65784 / 177330 / 439907 / 942630 | 845379 / 4179527 / 12895751 / 74978416 | 266542 / 1003864 / 3196782 / 8664101 | 266151 / 1002783 / 3193958 / 8657177 |
| core | 65 / 130 / 260 / 520 | 17859 / 30503 / 65325 / 163557 | 35202 / 82169 / 218491 / 4253214 | 29994 / 55121 / 135099 / 548367 | 29984 / 55062 / 134921 / 547762 |
| tactic | 54 / 108 / 216 / 433 | 11299 / 22261 / 53997 / 119068 | 29591 / 59744 / 1151726 / 1757575 | 22005 / 42162 / 189960 / 475425 | 21999 / 42135 / 189803 / 474985 |

Packed dag/store bytes in size order were 133647 / 267279 / 534543 / 1069071.

Packed literal/store bytes in size order were 57368 / 114712 / 229400 / 458776.

## Replay scenarios for 20,000,000 declarations

For each largest replay-family batch of D declarations the constant-rate scenario multiplies exact batch totals by 20,000,000 / D. The last column instead multiplies measured seconds by (20,000,000 / D)^p. Rates and seconds are rounded for display, projected bytes and fuel to the nearest unit. The exact inputs are above. These are sensitivity calculations. Repeating a process baseline in the RSS column inflates it, and allocator reuse, corpus composition and kernel limits make a single 20M-declaration process a different experiment. In particular the default wire limit is 100,000 declarations per file. The power scenario for a heterogeneous prefix can be wildly misleading. No analogous declaration forecast is implied by doubling atoms or local binders.

| Case | ns/decl | B/decl | RSS B/decl | Fuel/decl | Linear s | Bytes | RSS bytes | Fuel | Power s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dag/encode | 12205.984 | 147.010 | 3613.000 | — | 244.119687 | 2940195312 | 72260000000 | — | 19072.214754 |
| dag/k1 | 36057.472 | 147.010 | 2276.000 | 320.999 | 721.149438 | 2940195312 | 45520000000 | 6419985352 | 488.942233 |
| dag/arena | 15976.407 | 147.010 | 1223.000 | 296.000 | 319.528135 | 2940195312 | 24460000000 | 5919990234 | 5035.907959 |
| dag/retain | 24056.055 | 147.010 | 2588.000 | 227.000 | 481.121104 | 2940195312 | 51760000000 | 4539990234 | 452.031835 |
| dag/store | 458.281 | 261.004 | 2798.000 | — | 9.165625 | 5220073242 | 55960000000 | — | 15.872070 |
| literal/encode | 1728.780 | 43.003 | 1187.000 | — | 34.575605 | 860063477 | 23740000000 | — | 19177.561993 |
| literal/k1 | 1839.265 | 43.003 | 1111.000 | 19.000 | 36.785298 | 860063477 | 22220000000 | 380000000 | 22.021933 |
| literal/arena | 499.818 | 43.003 | 748.000 | 19.000 | 9.996357 | 860063477 | 14960000000 | 380000000 | 6.698577 |
| literal/retain | 983.194 | 43.003 | 927.000 | 14.000 | 19.663877 | 860063477 | 18540000000 | 280000000 | 35.614438 |
| literal/store | 116.077 | 112.006 | 1275.000 | — | 2.321533 | 2240117188 | 25500000000 | — | 5.235398 |
| c0/encode | 24730.954 | 682.508 | 13880.705 | — | 494.619078 | 13650169766 | 277614098626 | — | 6693.534122 |
| c0/k1 | 6414313.995 | 682.508 | 10254.901 | 64720.473 | 128286.279903 | 13650169766 | 205098011318 | 1294409458367 | 17603967.216547 |
| c0/arena | 4185635.159 | 682.508 | 114029.064 | 30508.355 | 83712.703185 | 13650169766 | 2280581277284 | 610167097817 | 59153711.689720 |
| c0/retain | 5124967.944 | 682.508 | 148340.100 | 29920.798 | 102499.358884 | 13650169766 | 2966802004850 | 598415957963 | 277162706.488172 |
| num/encode | 26252.090 | 383.846 | 9619.686 | — | 525.041800 | 7676924110 | 192393713902 | — | 276564.572897 |
| num/k1 | 3356812.814 | 383.846 | 6095.860 | 34795.623 | 67136.256279 | 7676924110 | 121917206179 | 695912451310 | 1148088937.841574 |
| num/arena | 538680.108 | 383.846 | 8131.482 | 4076.923 | 10773.602163 | 7676924110 | 162629630625 | 81538455339 | 143523.712057 |
| num/retain | 587794.030 | 383.846 | 8084.717 | 4055.957 | 11755.880604 | 7676924110 | 161694345198 | 81119140363 | 211757.237920 |
| data/encode | 18230.174 | 589.881 | 11859.945 | — | 364.603479 | 11797622028 | 237198898623 | — | 14915.577903 |
| data/k1 | 5910789.395 | 589.881 | 8445.757 | 46920.160 | 118215.787897 | 11797622028 | 168915143930 | 938403204005 | 5680116045.106660 |
| data/arena | 768647.447 | 589.881 | 10680.871 | 5421.840 | 15372.948949 | 11797622028 | 213617421777 | 108436808511 | 18133211.845433 |
| data/retain | 653967.556 | 589.881 | 11362.683 | 5417.508 | 13079.351114 | 11797622028 | 227253667084 | 108350150188 | 491622.896877 |
| core/encode | 14510.515 | 314.533 | 10870.154 | — | 290.210308 | 6290653846 | 217403076923 | — | 476700.995007 |
| core/k1 | 802520.704 | 314.533 | 8128.985 | 8179.258 | 16050.414077 | 6290653846 | 162579692308 | 163585153846 | 76694994.514342 |
| core/arena | 172358.035 | 314.533 | 9586.215 | 1054.552 | 3447.160692 | 6290653846 | 191724307692 | 21091038462 | 33294.385879 |
| core/retain | 140297.273 | 314.533 | 9531.077 | 1053.388 | 2805.945462 | 6290653846 | 190621538462 | 21067769231 | 533120.262239 |
| tactic/encode | 12382.767 | 274.984 | 10244.730 | — | 247.655335 | 5499676674 | 204894595843 | — | 1024561.849643 |
| tactic/k1 | 448463.337 | 274.984 | 9942.023 | 4059.065 | 8969.266744 | 5499676674 | 198840461894 | 81181293303 | 172920510.726967 |
| tactic/arena | 113046.076 | 274.984 | 11029.875 | 1097.979 | 2260.921524 | 5499676674 | 220597505774 | 21959584296 | 6795.099070 |
| tactic/retain | 123253.801 | 274.984 | 11493.395 | 1096.963 | 2465.076028 | 5499676674 | 229867898383 | 21939260970 | 164715.468488 |
