# Heather K1 scaling toward 20 million declarations

**74 curves, 296 isolated points, 21 time flags, three RSS flags and four checker limits.** This release run took 1m56.832s including a 6.59s incremental build. All replay fuel totals agreed with an independent unseeded search. The tables below come from the JSON run.

The independent terminal run (1m48.744s, warm build) reproduced all 21 time and three memory flags. It also flagged project.chain-warm (p = 1.35), tactic/encode and c0/encode. Treat those crossings as provisional. A separate full-tier spot check extended the warm chain to 256 links and took 124.598206 ms with 19,104 KiB peak RSS and zero misses. At 32,768 synthetic DAG declarations, reference replay took 442.057316 ms and default arena replay took 218.935104 ms. These spot checks are excluded from the four-point fits.

## Decisions supported by the measurements

1. **Bound truth-table work first.** Eight atoms took 1.060522247 s and 95,616 KiB, up from 34.635881 ms and 7,844 KiB at four. The four-point exponent 3.015 understates the final jump. Try the existing checked SAT path for larger formulas. Compare equivalent formulas before switching dispatch.
2. **Test interning on expensive proof batches.** Full num replay used 1.087230341 s and 42,684 KiB in the default arena versus 0.395926226 s and 9,908 KiB with retained, interned replay. The latter also computes hashes and keeps the prefix until drop. Isolate those differences before changing defaults. On the synthetic DAG the default arena is faster. Tactic arena RSS jumped from 2,832 to 12,480 KiB on the third point, triggering the adjacent-growth rule.
3. **Separate proof complexity from environment growth.** The reference tactic batch doubled from 108 to 216 declarations while fuel grew from 59,744 to 1,151,726. Replay of a more uniform opaque DAG stayed close to linear (K1 p = 1.036, arena p = 1.065). A 20M-declaration constant-rate scenario costs 145.049248 s at the latter rate but 17,148.743549 s at the full num arena rate. Profile per-declaration fuel outliers in the affected prefix intervals before optimizing global lookup.
4. **Balance proof composition and avoid rebuilding local contexts.** Calc and linarith both fail at 32 steps on depth, then at 64 on telescope size. The raw 80- and 160-binder theorems hit `crates/elab-v2-arena/src/lib.rs:569`. The arena itself checks 160 open domains in 38,748 ns. Ring succeeds on the two-variable square but exhausts its rewrite or kernel budget at the next three sizes. Fast rejection is excluded from time fits.
5. **Keep the opaque cutoff.** With 64 siblings, only one of 66 modules rechecked for an opaque or register edit. Signature and competing instance edits rechecked all 66. Warm chain p = 1.203 deserves a longer grid because `crates/k1-modules/src/lib.rs:489` walks the transitive import list even for a hit. Live snapshot DAGs contained 16, 28, 52 and 100 nodes. The fixed warmed proof had p = 0.044 across 64 to 512 extra definitions.

## Ten steepest completed time curves

Ranked by unrounded time exponent, with the last point's wall time and peak RSS. These code locations are hypotheses to test. No profiler attribution is implied.

| Rank | Curve | p | Last N | Last ms | Peak KiB | First place to profile and experiment |
|---|---:|---:|---:|---:|---:|---:|
| 1 | live.bool | 3.015 | 8 | 1060.522247 | 95616 | `crates/k1-tactics/src/live.rs:164` budgets 2^atoms rows. Test a checked CDCL certificate above a small truth-table cutoff. |
| 2 | tactic/k1 | 2.186 | 433 | 99.993905 | 4076 | `crates/k1/src/check.rs:92` infers application heads recursively. Count repeated subproof inference in the third prefix interval. |
| 3 | tactic/arena | 2.163 | 433 | 88.078256 | 12940 | `crates/k1-arena/src/check.rs:172` caches only closed judgments. Measure context-keyed hits for open proof terms before widening reuse. |
| 4 | core/arena | 2.111 | 518 | 187.691595 | 7800 | `crates/k1-arena/src/reduce.rs:162` creates demand memoization per head reduction. Measure repeats across calls within a declaration. |
| 5 | data/k1 | 2.070 | 755 | 367.358697 | 5108 | `crates/k1/src/reduce.rs:124` unpacks constructor spines. Test reuse of decompositions inside nested eliminations. |
| 6 | data/arena | 2.001 | 755 | 332.602980 | 6312 | `crates/k1-arena/src/check.rs:220` substitutes dependent codomains. Count traversed nodes per application and test scoped substitution reuse. |
| 7 | core/k1 | 1.928 | 518 | 229.262412 | 3972 | `crates/k1/src/reduce.rs:35` instantiates unfolded definitions. Count repeated closed instantiations and test a scoped cache. |
| 8 | num/k1 | 1.789 | 1268 | 1417.836907 | 7632 | `crates/k1/src/reduce.rs:30` substitutes each beta argument. Profile repeated closed arithmetic reductions before specializing them. |
| 9 | calc.fit | 1.684 | 16 | 4.551930 | 4368 | `crates/k1-tactics/src/calc.rs:252` grows a left-associated proof. Compare balanced transitivity trees at fixed step count. |
| 10 | linarith.fit | 1.668 | 16 | 3.489605 | 4392 | `crates/elab-v2-arena/src/tactics.rs:748` shifts local bounds, then builds a calc path. Compare a balanced composition after the same scan. |

## What ran

The baseline is `origin/master` at `32d2b1270`. Run `cargo run --release -p heather-k1-bench -- --scale-suite --json` from the repository root. Omit `--json` for the terminal tables. The machine reported an AMD EPYC 9V74, a four-CPU quota, 16 GiB of memory, Linux 6.18.64 and rustc 1.100.1. Inputs are deterministic. CPU scheduling, hashing, page cache and filesystem latency can change results.

Each point has its own process. Wall time excludes generation and parsing for source cases, includes module parsing and filesystem work for project builds, and includes checking and dropping replay results. After one warmup the median uses five samples, or three for warmups of at least 50 ms. Worker VmHWM includes setup, allocator retention and all repetitions. Wire preparation and fuel checks run in separate processes. Fuel is the minimum accepting shared replay budget. Binary search treats only Fuel as exhaustion. Expensive corpus points first test a previous boundary and its predecessor, falling back to search on any change. Checker fuel units differ.

Fit p by least squares on all four pairs of natural logs using actual N. TIME flags p > 1.25, BYTES uses the same threshold for stored bytes, and RSS flags a slope above 1.25, a peak of at least 1 GiB or a greater than threefold adjacent jump. LIMIT suppresses the time fit for mixed successes and resource failures. A slope on four inputs is a screening statistic. Only the Boolean enumerator here has direct source evidence for exponential work.

- **Projects** have one shared class and operator instance, N siblings or N layers of width one or three, and a join. Each unit registers a row. Cold builds start with an empty project cache, with no OS cache flush. Warm builds and edits start from newly seeded caches. Edits change an opaque theorem body, an axiom type, a registration or a competing instance. Diamond cutoff edits the shared opaque theorem.
- **Elaboration** measures a shadowed let and equality rewrite chain among N binders, a direct arena check of N open domains, nested dependent record projection and η, and two-parent class diamonds. Instance tests exercise same-head candidates with a failing premise, missing queries and a chain of prerequisite dictionaries. Unification nests a delayed F(0) constraint solved under a lambda and separately rolls back flexible candidates with different missing premises. Mutual blocks have two families with N cross-recursive constructors each plus a leaf. Indexed matches have two scrutinees and N² arms, so even linear work per arm can flag.
- **Tactics** use N noise binders, floor(N/4)+1 inequalities and predecessor lowered to truncated subtraction for omega. Ring reverses N+1 variables in a square, then a cube at N ≥ 4. The sum control is degree one. Local simp scans for the last rule and local rw composes N rewrites. Global rules are registered and named explicitly. Misses leave a false endpoint. Calc and linarith use adjacent local bounds. Fit rows stay below limits. Blocks measure N/8 separate eight-step proofs.
- **Live** uses checked Heather programs through TacRunner. Boolean conjunctions grow by atom count. LRAT and CDCL add redundant clauses and locals to a contradiction, CutSat grows context around a fixed certificate and search tries N wrong candidates before success. Snapshot uses a separate live TacHost producer with nested marks and reverse restores. Prefix measures a fixed two-atom proof after warming a module with N extra definitions. These are end-to-end theorem extensions, including bridge and final checks.
- **Replay** compares encoding, reference replay, arena replay and interned Arena::from_wire (retain). Synthetic proofs link dependent identity types through twelve nested applications per declaration or prove reflexivity near u64::MAX. Store opens packed data and reads all bodies. Real batches use dependency-ordered wire prefixes starting at floor(D/8), ending at the complete corpus. Core uses when.hthr, the others entry.hthr. Changing proof mix can dominate a corpus slope. Compare fuel per declaration and synthetic controls before attributing growth to the size of the checked environment.


## All four measurements

Each cell gives **N / median ns / peak KiB**. A trailing ! marks a rejected input. The three exponents describe time, process high-water RSS and total bytes. A dash means the metric is unavailable or the time curve hit a limit.

| Case | 1 | 2 | 3 | 4 | p | RSS p | Bytes p | Flags |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| project.wide | 8 / 10041043 / 4448 | 16 / 20927195 / 4536 | 32 / 32290697 / 4908 | 64 / 80477846 / 5196 | 0.963 | 0.079 | 0.855 | — |
| project.chain | 8 / 23055742 / 4164 | 16 / 41588493 / 4432 | 32 / 84867986 / 4584 | 64 / 213584714 / 5628 | 1.066 | 0.135 | 0.855 | — |
| project.diamond | 4 / 24745076 / 4412 | 8 / 43521166 / 4692 | 16 / 77532807 / 5320 | 32 / 174768143 / 7016 | 0.929 | 0.219 | 0.897 | — |
| project.warm | 8 / 1319304 / 4416 | 16 / 2024940 / 4616 | 32 / 3373283 / 4948 | 64 / 7096555 / 5312 | 0.802 | 0.090 | 0.855 | — |
| project.chain-warm | 16 / 2876086 / 4316 | 32 / 4370175 / 4712 | 64 / 13457528 / 5552 | 128 / 31884200 / 8540 | 1.203 | 0.319 | 0.920 | — |
| project.diamond-cut | 4 / 3205695 / 4504 | 8 / 5289734 / 4692 | 16 / 7133622 / 5372 | 32 / 22019840 / 7448 | 0.877 | 0.237 | 0.897 | — |
| project.opaque | 8 / 4167638 / 4404 | 16 / 5779566 / 4692 | 32 / 5108131 / 4952 | 64 / 8128155 / 5308 | 0.271 | 0.089 | 0.855 | — |
| project.signature | 8 / 9857989 / 4500 | 16 / 16091490 / 4596 | 32 / 36534777 / 4860 | 64 / 48076060 / 5256 | 0.804 | 0.075 | 0.854 | — |
| project.register | 8 / 2150029 / 4528 | 16 / 2751809 / 4584 | 32 / 4280760 / 4784 | 64 / 8168326 / 5320 | 0.641 | 0.076 | 0.851 | — |
| project.instance | 8 / 12617114 / 4468 | 16 / 20110063 / 4704 | 32 / 35812786 / 4904 | 64 / 55086184 / 5240 | 0.721 | 0.075 | 0.844 | — |
| context | 20 / 543762 / 4064 | 40 / 1699219 / 4136 | 80 / 791 / 3684 ! | 160 / 1202 / 3580 ! | — | -0.072 | — | LIMIT |
| context.open | 20 / 5749 / 2416 | 40 / 10586 / 2528 | 80 / 20531 / 2608 | 160 / 38748 / 2524 | 0.921 | 0.023 | — | — |
| context.fit | 6 / 81553 / 3896 | 12 / 251641 / 4136 | 24 / 686327 / 4084 | 48 / 2222068 / 4496 | 1.575 | 0.060 | — | TIME |
| records | 4 / 45609 / 3552 | 8 / 106601 / 3728 | 12 / 202946 / 4036 | 16 / 368537 / 3912 | 1.480 | 0.084 | — | TIME |
| classes | 4 / 107843 / 3744 | 8 / 194284 / 3868 | 12 / 280223 / 3808 | 16 / 365142 / 3736 | 0.878 | 0.001 | — | — |
| search.hit | 4 / 5058 / 3692 | 8 / 6910 / 3636 | 16 / 9825 / 3784 | 32 / 17296 / 3564 | 0.583 | -0.010 | — | — |
| search.miss | 4 / 3686 / 3612 | 8 / 5077 / 3748 | 16 / 8463 / 3908 | 32 / 15854 / 3816 | 0.705 | 0.030 | — | — |
| superclass | 2 / 5869 / 3620 | 4 / 10346 / 3764 | 8 / 19650 / 3732 | 16 / 54523 / 3904 | 1.057 | 0.031 | — | — |
| unify | 4 / 15533 / 3748 | 8 / 27702 / 3680 | 16 / 40832 / 3640 | 32 / 69585 / 3848 | 0.705 | 0.010 | — | — |
| unify.rollback | 4 / 8943 / 3760 | 8 / 13080 / 3652 | 16 / 24147 / 3876 | 32 / 42814 / 3812 | 0.766 | 0.015 | — | — |
| mutual | 4 / 35994 / 3784 | 8 / 70267 / 3716 | 16 / 124979 / 3772 | 32 / 222967 / 3880 | 0.872 | 0.013 | — | — |
| indexed | 4 / 98018 / 3960 | 8 / 188946 / 4008 | 16 / 420115 / 3964 | 32 / 1449631 / 4348 | 1.281 | 0.039 | — | TIME |
| omega | 4 / 27658171 / 6460 | 8 / 33512038 / 6804 | 16 / 42048009 / 8052 | 32 / 76367248 / 11116 | 0.472 | 0.259 | — | — |
| ring | 1 / 48473420 / 5360 | 2 / 57546123 / 4880 ! | 4 / 7563762 / 4640 ! | 8 / 7209447 / 4608 ! | — | -0.073 | — | LIMIT |
| ring.sum | 1 / 9888927 / 4400 | 2 / 11952185 / 4672 | 4 / 16744618 / 4856 | 8 / 40227532 / 6908 | 0.656 | 0.201 | — | — |
| simp.local | 4 / 112630 / 4084 | 8 / 291481 / 4176 | 16 / 739157 / 4032 | 32 / 2435361 / 4240 | 1.465 | 0.011 | — | TIME |
| rw.local | 4 / 196627 / 4172 | 8 / 533887 / 4164 | 16 / 1679208 / 4340 | 32 / 5247962 / 4344 | 1.587 | 0.023 | — | TIME |
| simp.last | 8 / 74773 / 3912 | 16 / 120132 / 4032 | 32 / 170698 / 4032 | 64 / 311301 / 4048 | 0.668 | 0.015 | — | — |
| simp.miss | 8 / 50877 / 3900 | 16 / 88053 / 4220 | 32 / 141884 / 4120 | 64 / 255757 / 4224 | 0.768 | 0.031 | — | — |
| rw.last | 4 / 114673 / 4172 | 8 / 212350 / 4028 | 16 / 411643 / 4180 | 32 / 810075 / 4300 | 0.942 | 0.018 | — | — |
| rw.miss | 4 / 34482 / 3936 | 8 / 60332 / 3972 | 16 / 119691 / 4008 | 32 / 220683 / 4052 | 0.902 | 0.014 | — | — |
| linarith | 8 / 876235 / 4252 | 16 / 3827134 / 4328 | 32 / 19112609 / 4552 ! | 64 / 6150 / 4456 ! | — | 0.028 | — | LIMIT |
| calc | 8 / 1027163 / 4216 | 16 / 4607133 / 4364 | 32 / 22615483 / 4584 ! | 64 / 6680 / 4296 ! | — | 0.015 | — | LIMIT |
| calc.fit | 2 / 133852 / 4132 | 4 / 347054 / 4188 | 8 / 1037398 / 4148 | 16 / 4551930 / 4368 | 1.684 | 0.023 | — | TIME |
| linarith.fit | 2 / 108464 / 4196 | 4 / 242326 / 4312 | 8 / 765447 / 4184 | 16 / 3489605 / 4392 | 1.668 | 0.015 | — | TIME |
| calc.blocks | 8 / 1155457 / 4340 | 16 / 2119514 / 4372 | 32 / 4265898 / 4344 | 64 / 9310752 / 4424 | 1.004 | 0.007 | — | — |
| linarith.blocks | 8 / 772448 / 4192 | 16 / 1520698 / 4292 | 32 / 2996479 / 4240 | 64 / 6359732 / 4428 | 1.010 | 0.022 | — | — |
| live.bool | 1 / 1937799 / 5180 | 2 / 4753274 / 5596 | 4 / 34635881 / 7844 | 8 / 1060522247 / 95616 | 3.015 | 1.311 | — | TIME+RSS |
| live.lrat | 1 / 776193 / 5420 | 2 / 912288 / 5408 | 4 / 1070228 / 5416 | 8 / 1696704 / 5464 | 0.362 | 0.004 | — | — |
| live.cdcl | 1 / 4491669 / 6844 | 2 / 4815829 / 6844 | 4 / 6090806 / 6808 | 8 / 7403520 / 7016 | 0.250 | 0.010 | — | — |
| live.cutsat | 1 / 1693470 / 6148 | 2 / 1854192 / 6408 | 4 / 1609602 / 6252 | 8 / 1654641 / 6076 | -0.030 | -0.009 | — | — |
| live.search | 1 / 374086 / 4928 | 2 / 532295 / 4920 | 4 / 851497 / 5132 | 8 / 1519927 / 4940 | 0.675 | 0.007 | — | — |
| live.snapshot | 4 / 30616 / 3808 | 8 / 62875 / 3960 | 16 / 106400 / 4092 | 32 / 195546 / 4188 | 0.878 | 0.046 | — | — |
| live.prefix | 64 / 5276074 / 5520 | 128 / 5035961 / 5472 | 256 / 4744010 / 5520 | 512 / 5959807 / 5676 | 0.044 | 0.013 | — | — |
| dag/encode | 512 / 1060443 / 3836 | 1024 / 5394889 / 5228 | 2048 / 4704651 / 8196 | 4096 / 11055829 / 14356 | 0.995 | 0.636 | 1.000 | — |
| dag/k1 | 512 / 5905205 / 3152 | 1024 / 12672853 / 3864 | 2048 / 26095319 / 5576 | 4096 / 50833277 / 9008 | 1.036 | 0.507 | 1.000 | — |
| dag/arena | 512 / 3291705 / 2948 | 1024 / 6804885 / 3076 | 2048 / 14880681 / 3704 | 4096 / 29706086 / 5548 | 1.065 | 0.300 | 1.000 | — |
| dag/retain | 512 / 5461304 / 3204 | 1024 / 11765662 / 4356 | 2048 / 24269870 / 6252 | 4096 / 47740924 / 10236 | 1.043 | 0.555 | 1.000 | — |
| dag/store | 512 / 124278 / 3348 | 1024 / 248696 / 4344 | 2048 / 510902 / 6688 | 4096 / 1094885 / 11140 | 1.046 | 0.583 | 1.000 | — |
| literal/encode | 512 / 176466 / 2560 | 1024 / 381567 / 2684 | 2048 / 722462 / 3384 | 4096 / 1506747 / 4668 | 1.020 | 0.293 | 1.000 | — |
| literal/k1 | 512 / 476069 / 2568 | 1024 / 983767 / 2616 | 2048 / 2036858 / 3192 | 4096 / 4187628 / 4400 | 1.046 | 0.262 | 1.000 | — |
| literal/arena | 512 / 206552 / 2468 | 1024 / 397070 / 2544 | 2048 / 830795 / 2688 | 4096 / 1524154 / 2872 | 0.972 | 0.074 | 1.000 | — |
| literal/retain | 512 / 317770 / 2616 | 1024 / 691055 / 2552 | 2048 / 1344442 / 2876 | 4096 / 2806812 / 3616 | 1.039 | 0.157 | 1.000 | — |
| literal/store | 512 / 44468 / 2656 | 1024 / 98689 / 3076 | 2048 / 177779 / 3516 | 4096 / 371251 / 5032 | 1.003 | 0.296 | 1.000 | — |
| c0/encode | 116 / 925008 / 3472 | 232 / 5452802 / 8160 | 464 / 7903725 / 9708 | 933 / 14528217 / 15304 | 1.242 | 0.665 | 1.106 | — |
| c0/k1 | 116 / 82006371 / 3260 | 232 / 677190352 / 5868 | 464 / 876876134 / 7536 | 933 / 1221771043 / 10428 | 1.203 | 0.538 | 1.106 | — |
| c0/arena | 116 / 92696076 / 11348 | 232 / 701247857 / 24040 | 464 / 878974253 / 24672 | 933 / 1016584801 / 27288 | 1.066 | 0.382 | 1.106 | — |
| c0/retain | 116 / 77590877 / 4532 | 232 / 358304492 / 9848 | 464 / 465415224 / 12080 | 933 / 631564875 / 12852 | 0.942 | 0.479 | 1.106 | — |
| num/encode | 158 / 885798 / 3296 | 316 / 1999672 / 4180 | 632 / 5756399 / 8096 | 1268 / 8869545 / 10296 | 1.148 | 0.588 | 1.021 | — |
| num/k1 | 158 / 43016692 / 3040 | 316 / 86505448 / 3796 | 632 / 599026698 / 5792 | 1268 / 1417836907 / 7632 | 1.789 | 0.459 | 1.021 | TIME |
| num/arena | 158 / 50977147 / 3476 | 316 / 92728061 / 3932 | 632 / 537579832 / 28384 | 1268 / 1087230341 / 42684 | 1.576 | 1.369 | 1.021 | TIME+RSS |
| num/retain | 158 / 43596799 / 3296 | 316 / 81022030 / 4256 | 632 / 225365430 / 7344 | 1268 / 395926226 / 9908 | 1.101 | 0.554 | 1.021 | — |
| data/encode | 94 / 340705 / 2692 | 188 / 888272 / 3096 | 376 / 2984380 / 5384 | 755 / 4190884 / 6784 | 1.259 | 0.479 | 1.148 | TIME |
| data/k1 | 94 / 4979585 / 2552 | 188 / 44324979 / 3056 | 376 / 194115931 / 4020 | 755 / 367358697 / 5108 | 2.070 | 0.339 | 1.148 | TIME |
| data/arena | 94 / 5118826 / 2632 | 188 / 41744099 / 3328 | 376 / 165575651 / 4804 | 755 / 332602980 / 6312 | 2.001 | 0.431 | 1.148 | TIME |
| data/retain | 94 / 6448876 / 2696 | 188 / 27123693 / 3256 | 376 / 90453796 / 4724 | 755 / 173076767 / 6204 | 1.595 | 0.414 | 1.148 | TIME |
| core/encode | 64 / 185640 / 2548 | 128 / 373274 / 2756 | 256 / 907612 / 3204 | 518 / 2711658 / 5408 | 1.283 | 0.346 | 1.068 | TIME |
| core/k1 | 64 / 3378445 / 2504 | 128 / 5126808 / 2664 | 256 / 10891089 / 2980 | 518 / 229262412 / 3972 | 1.928 | 0.215 | 1.068 | TIME |
| core/arena | 64 / 1820141 / 2600 | 128 / 4698722 / 2636 | 256 / 10214116 / 2952 | 518 / 187691595 / 7800 | 2.111 | 0.491 | 1.068 | TIME |
| core/retain | 64 / 2586088 / 2708 | 128 / 4373770 / 2820 | 256 / 11668484 / 2972 | 518 / 58252934 / 4840 | 1.483 | 0.258 | 1.068 | TIME |
| tactic/encode | 54 / 151038 / 2596 | 108 / 305883 / 2756 | 216 / 782453 / 3364 | 433 / 1869055 / 4376 | 1.223 | 0.255 | 1.146 | — |
| tactic/k1 | 54 / 1679929 / 2468 | 108 / 3291955 / 2644 | 216 / 60259092 / 3332 | 433 / 99993905 / 4076 | 2.186 | 0.250 | 1.146 | TIME |
| tactic/arena | 54 / 1670545 / 2588 | 108 / 3094217 / 2832 | 216 / 69664157 / 12480 | 433 / 88078256 / 12940 | 2.163 | 0.909 | 1.146 | TIME+RSS |
| tactic/retain | 54 / 2006463 / 2700 | 108 / 3725791 / 2636 | 216 / 22483359 / 3468 | 433 / 42509136 / 4744 | 1.579 | 0.283 | 1.146 | TIME |

## Project files and invalidation

Values follow the same four sizes. Bytes count the active segment and registry files referenced by each build. The cache may also contain superseded files.

| Case | Declarations | Checked modules | .k1s bytes | .k1r bytes |
|---|---:|---:|---:|---:|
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
|---|---:|---:|---:|---:|---:|
| project.wide | 1133490.789 | 571.775 | 22669.815775 | 9432676056 | 2002816901 |
| project.chain | 3008235.408 | 571.775 | 60164.708169 | 9432676056 | 2002816901 |
| project.diamond | 1696778.087 | 581.165 | 33935.561748 | 9577864078 | 2045436893 |
| project.warm | 99951.479 | 571.775 | 1999.029577 | 9432676056 | 2002816901 |
| project.chain-warm | 236179.259 | 586.319 | 4723.585185 | 9654222222 | 2072148148 |
| project.diamond-cut | 213784.854 | 581.165 | 4275.697087 | 9577864078 | 2045436893 |
| project.opaque | 114481.056 | 571.775 | 2289.621127 | 9432676056 | 2002816901 |
| project.signature | 677127.606 | 571.901 | 13542.552113 | 9435211268 | 2002816901 |
| project.register | 115046.845 | 572.606 | 2300.936901 | 9432676056 | 2019436620 |
| project.instance | 765085.889 | 598.514 | 15301.717778 | 9987500000 | 1982777778 |

## Replay inputs and verified fuel totals

Each checker consumed the same wire for a given prefix. Entries are exact batch totals in size order. A nominal block counts as one wire declaration. Store sizes are for separately packed interface/body envelopes.

| Input | Declarations | Wire bytes | K1 fuel | Arena fuel | Retained arena fuel |
|---|---:|---:|---:|---:|---:|
| dag | 512 / 1024 / 2048 / 4096 | 75304 / 150568 / 301096 / 602152 | 164349 / 328701 / 657405 / 1314813 | 151550 / 303102 / 606206 / 1212414 | 116222 / 232446 / 464894 / 929790 |
| literal | 512 / 1024 / 2048 / 4096 | 22029 / 44045 / 88077 / 176141 | 9728 / 19456 / 38912 / 77824 | 9728 / 19456 / 38912 / 77824 | 7168 / 14336 / 28672 / 57344 |
| c0 | 116 / 232 / 464 / 933 | 61750 / 296256 / 446877 / 699012 | 1354629 / 12890447 / 18455752 / 22978029 | 1288424 / 9360549 / 12504470 / 15014301 | 617881 / 3203338 / 3871950 / 5108082 |
| num | 158 / 316 / 632 / 1268 | 59262 / 117100 / 288579 / 465387 | 961663 / 1754891 / 12456774 / 30189445 | 841172 / 1545622 / 10177681 / 23895022 | 411056 / 749781 / 2043385 / 3769854 |
| data | 94 / 188 / 376 / 755 | 23636 / 60684 / 147471 / 250564 | 99118 / 764984 / 3243849 / 6056564 | 87860 / 593606 / 2131057 / 4184658 | 49139 / 235862 / 774462 / 1422547 |
| core | 64 / 128 / 256 / 518 | 17699 / 29726 / 64417 / 163110 | 34966 / 79297 / 216619 / 4247366 | 37401 / 80546 / 218923 / 3010140 | 29733 / 53474 / 132919 / 546436 |
| tactic | 54 / 108 / 216 / 433 | 11299 / 22261 / 53997 / 119068 | 29591 / 59744 / 1151726 / 1757575 | 29574 / 54451 / 1137009 / 1600816 | 21999 / 42135 / 189803 / 474985 |

dag store bytes — 133647 / 267279 / 534543 / 1069071.

literal store bytes — 57368 / 114712 / 229400 / 458776.

## Replay scenarios for 20,000,000 declarations

For each largest replay-family batch of D declarations the constant-rate scenario multiplies exact batch totals by 20,000,000 / D. The last column instead multiplies measured seconds by (20,000,000 / D)^p. Rates and seconds are rounded for display, projected bytes and fuel to the nearest unit. The exact inputs are above. These are sensitivity calculations. Repeating a process baseline in the RSS column inflates it, and allocator reuse, corpus composition and kernel limits make a single 20M-declaration process a different experiment. In particular the default wire limit is 100,000 declarations per file. The power scenario for a heterogeneous prefix can be wildly misleading. No analogous declaration forecast is implied by doubling atoms or local binders.

| Case | ns/decl | B/decl | RSS B/decl | Fuel/decl | Linear s | Bytes | RSS bytes | Fuel | Power s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| dag/encode | 2699.177 | 147.010 | 3589.000 | — | 53.983540 | 2940195312 | 71780000000 | — | 51.681862 |
| dag/k1 | 12410.468 | 147.010 | 2252.000 | 320.999 | 248.209360 | 2940195312 | 45040000000 | 6419985352 | 336.753662 |
| dag/arena | 7252.462 | 147.010 | 1387.000 | 296.000 | 145.049248 | 2940195312 | 27740000000 | 5919990234 | 252.004965 |
| dag/retain | 11655.499 | 147.010 | 2559.000 | 227.000 | 233.109980 | 2940195312 | 51180000000 | 4539990234 | 335.390496 |
| dag/store | 267.306 | 261.004 | 2785.000 | — | 5.346118 | 5220073242 | 55700000000 | — | 7.875330 |
| literal/encode | 367.858 | 43.003 | 1167.000 | — | 7.357163 | 860063477 | 23340000000 | — | 8.740924 |
| literal/k1 | 1022.370 | 43.003 | 1100.000 | 19.000 | 20.447402 | 860063477 | 22000000000 | 380000000 | 30.237714 |
| literal/arena | 372.108 | 43.003 | 718.000 | 19.000 | 7.442158 | 860063477 | 14360000000 | 380000000 | 5.844095 |
| literal/retain | 685.257 | 43.003 | 904.000 | 14.000 | 13.705137 | 860063477 | 18080000000 | 280000000 | 19.067204 |
| literal/store | 90.637 | 112.006 | 1258.000 | — | 1.812749 | 2240117188 | 25160000000 | — | 1.865528 |
| c0/encode | 15571.508 | 749.209 | 16796.673 | — | 311.430161 | 14984180064 | 335933461951 | — | 3485.168458 |
| c0/k1 | 1309508.085 | 749.209 | 11445.093 | 24628.113 | 26190.161693 | 14984180064 | 228901864952 | 492562250804 | 197981.297921 |
| c0/arena | 1089587.139 | 749.209 | 29949.531 | 16092.498 | 21791.742787 | 14984180064 | 598990610932 | 321849967846 | 41992.440156 |
| c0/retain | 676918.408 | 749.209 | 14105.518 | 5474.900 | 13538.368167 | 14984180064 | 282110353698 | 109498006431 | 7629.454169 |
| num/encode | 6994.909 | 367.024 | 8314.751 | — | 139.898186 | 7340488959 | 166295015773 | — | 584.532009 |
| num/k1 | 1118167.908 | 367.024 | 6163.382 | 23808.711 | 22363.358155 | 7340488959 | 123267634069 | 476174211356 | 46075188.523409 |
| num/arena | 857437.177 | 367.024 | 34470.360 | 18844.655 | 17148.743549 | 7340488959 | 689407192429 | 376893091483 | 4475604.260791 |
| num/retain | 312244.658 | 367.024 | 8001.413 | 2973.071 | 6244.893155 | 7340488959 | 160028264984 | 59461419558 | 16559.262456 |
| data/encode | 5550.840 | 331.873 | 9201.081 | — | 111.016795 | 6637456954 | 184021615894 | — | 1544.596472 |
| data/k1 | 486567.811 | 331.873 | 6927.936 | 8021.939 | 9731.356212 | 6637456954 | 138558728477 | 160438781457 | 527771647.694694 |
| data/arena | 440533.748 | 331.873 | 8560.911 | 5542.593 | 8810.674967 | 6637456954 | 171218225166 | 110851867550 | 236528041.279994 |
| data/retain | 229240.751 | 331.873 | 8414.432 | 1884.168 | 4584.815020 | 6637456954 | 168288635762 | 37683364238 | 1954148.909439 |
| core/encode | 5234.861 | 314.884 | 10690.718 | — | 104.697220 | 6297683398 | 213814362934 | — | 2074.173498 |
| core/k1 | 442591.529 | 314.884 | 7851.985 | 8199.548 | 8851.830579 | 6297683398 | 157039691120 | 163990965251 | 159669226.968587 |
| core/arena | 362338.986 | 314.884 | 15419.305 | 5811.081 | 7246.779730 | 6297683398 | 308386100386 | 116221621622 | 900904854.027190 |
| core/retain | 112457.402 | 314.884 | 9567.876 | 1054.896 | 2249.148031 | 6297683398 | 191357528958 | 21097915058 | 371090.626302 |
| tactic/encode | 4316.524 | 274.984 | 10348.785 | — | 86.330485 | 5499676674 | 206975704388 | — | 948.037783 |
| tactic/k1 | 230932.806 | 274.984 | 9639.316 | 4059.065 | 4618.656120 | 5499676674 | 192786327945 | 81181293303 | 1565601526.605081 |
| tactic/arena | 203413.986 | 274.984 | 30601.755 | 3697.035 | 4068.279723 | 5499676674 | 612035103926 | 73940692841 | 1080713831.319429 |
| tactic/retain | 98173.524 | 274.984 | 11219.067 | 1096.963 | 1963.470485 | 5499676674 | 224381339492 | 21939260970 | 987384.746129 |
