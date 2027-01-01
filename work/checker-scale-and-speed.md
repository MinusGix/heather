---
title: Speed up checking 100×–1000× via unified data design and fast scaling microbenchmarks
reviewed: 2027-01-01
---
## Done when
Checking the full library (`lib/`, ~1,860–1,866 files / ~28.3 MB) runs in seconds rather than ~734 CPU-seconds, warm and incremental edits stay sub-second, `let`-chain exponential blowups and accidental unary `Nat` countdowns are structurally prevented (with loud diagnostics whenever unary reduction or hidden fuel burns occur), and every architectural layer is guarded by a sub-10-second scaling and cost-per-unit microbenchmark suite.

## Evidence
- **Baseline full-library profile** (`target/library-profile.json`, 1,866 files, 593,512 lines, 28.32 MB): parsing takes **1.68 CPU-s** while full checking takes **733.62 CPU-s** (436× slower than parsing; ~12.5 ms/decl; 187.6 s wall on 4 cores; ~415 MB cache / ~4,500 files per checker version).
- **Five measured buckets**:
  1. Per-module cache & import churn: **161.8 s (22.1%)** flat across all modules (`write cache` 60.9 s, `load imports` 48.1 s, `plan imports` 16.5 s, `kernel imports` 12.3 s, `compare imports` 9.8 s, `index imports` 9.6 s).
  2. Three-world representation boundary (`solve::Arena` vs `k1_arena::Arena` vs `k1::Expr`/`k1::Draft`): **52.2 s (7.1%)** direct (`copy for tactics` 27.0 s, `export` 25.2 s) plus duplicate evaluators.
  3. Concentrated tactic blowups: **204.8 s (27.9%)** (`omega` 126.9 s—~63 s from unary `ElimNat` countdown in `facts.rs` alone, led by `Automaton::number_of_sign` at 40.9 s; `ground` 44.0 s; `read` 18.7 s).
  4. Kernel evaluation & checking: **188.5 s (25.7%)** (`kernel declarations` 152.9 s, `kernel questions` 35.6 s; `kernel/closed bitvec loop` = 3.9 µs/iter in NbE).
  5. Elaborator per-decl floor: **126.3 s (17.2%)** (1.95 ms/decl average vs 9.2 µs/decl for plain defs; `ifs with mut + word` = 772 µs/if, `rw below binder` = 4.0 ms/conj, `positivity quotients` = 3.4 ms/div).
- **Phase 0 landed (fast scaling & cost-per-unit microbenchmark suite)** in [crates/k1-bench](../crates/k1-bench/README.md) (`micro.rs`, `scale.rs`, `--suite`, `--table`, `--limit`, warm `target/k1-cache` via `Opened::extend`):
  - Runs all benchmarks (`micro + scale + projects`) in **~8 s** wall time (0.07 s stdlib load) and automatically flags exponential/quadratic slopes, high `µs/unit`, and high `B/unit`.
- **Phase 1 landed (`omega` DAG safety, unary `ElimNat` guards + warning tripwire, `evaluate_nat`, relevance slicing)**:
  - Full library cold CPU dropped **733.6 s → 684.0 s** (`omega` **126.9 s → 54.09 s, 2.35×**; `Automaton::number_of_sign` **38.77 s → 84.7 ms / 458×**; longest import chain **~126 s → 85.5 s**).
- **Phase 2 landed (Waves 2A–2C + unary kernel shortcuts)** (`314becc6`..`654d8eb0`):
  - Direct arena-to-wire export, precomputed segment/registry metadata, O(1) slot cursor, opaque kernel-minted `CheckedEntry` direct cross-arena transfer & `Speller` elision, and `add_step`/`mul_stuck`/`pow2` unary shortcuts in `k1-arena`. Full library cold CPU **684.0 s → 632.0 s** (Pillar 1 **159.7 s → 101.5 s**, `kernel:questions` **35.6 s → 18.7 s**).
- **Phase 3 (Waves 3A–3C) landed** (`1ca7723f`, `79fb3956`, `459bdc4b`, merged in `99090f71`):
  - Retired live `k1::Draft` mirror via `KernelEnv`/`ArenaEnv` + atomic `k1-arena::Arena::add_batch`/`check_batch`; optimized `lift.rs`/`bridge.rs`; dense bitsets in `age_pairs_and_brings`, single-pass `encode_def_and_sig`, deduplicated `reads_stamp`, unscoped canonical `asked` lookups. Full library cold CPU **632.03 s → 436.66 s** (wall **111.86 s**, longest chain **57.34 s**, `copy for tactics` **0.00 s**, `write cache` **14.63 s**, `kernel:declarations` **95.13 s**).
- **Phase 4 (Elaborator & Tactic Cliff Sweep + Pillar 5 Waves E1–E3) landed** on `perf/cliff-sweep-and-elab-simplify` (`6f94256e`, `39e4c65b`, `c51828f0`, `1ae0a959`, `decc4fb4`, `edf86602`, `600c010c`, `a563f865`, `e9c5fbd8`, `0c146579`), keeping `crates/k1` and `crates/k1-arena` untouched:
  - **Tooling & Cliff Sweep (`6f94256e`, `39e4c65b`, `c51828f0`, `1ae0a959`)**: added `scripts/perf audit`, `HEATHER_WARN_BURN=1`, and new cliff benchmarks (`elab/conversion unary elimnat`, `elab/deep ctx bind_some`, `omega/distinct bitvec atoms`, `ground/small fn bitvec eq`); eliminated silent-`GAS` via capped `fits_goal` trial + bounded `led_by_goal`, guarded recursive large-lit `ElimNat` in `conversion::reduce_head`, fixed O(D²) `plainer::settle_names`, added shallow given-equation pass in `ground`, and eliminated `omega` atom-conversion, `sound_deep`, DAG `strip_proofs`, and hypothesis-reread cliffs.
  - **Elaborator Simplification Waves E1–E3 (`decc4fb4`, `edf86602`, `600c010c`, `a563f865`, `e9c5fbd8`)**: zonked `ty_inner` (dropping dead outer parameters from `::loop` signatures across `lib/`, `examples/`, `bench/`, and CLI tests), batched `have`, O(1) `is_ground`/`unsolved`/`About.free`/`Arena::least_free`, closed `Questions::instances` (with single-pass `Arena.sent`-memoized `closed_kernel_expr`) + uniform binary-relation `Decide` cache, plain `if`, `(Implicit, Inst, Explicit)` synthesizing-arg fast path, DAG-memoized `values::written_out`, `ArenaStamp`-guarded polymorphic `OpCache`, `lacks_import()` retry short-circuit, `rw` `Iff` preload + direct binder traversal (`has_part_at`, `under_binder`, `iff_and_congr`/`iff_or_congr`, `bad_templates`), `positivity` `SimpleRule`/incremental `can_sum_sign`/`solve_parts`, `tactic:read` lazy `Missing`/`MissedWhy` formatting + trimmed-context `Reader::instances`/`decides` memoization, and theorem-only `together.rs` helper-walker hiring.
  - **Measured full library (`scripts/test --library`, 1,860 files / 58,747 declarations + 70 tests, clean cold `rm -rf target/k1-cache`)**:
    - Total cold CPU: **733.62 s (baseline) → 436.66 s (Phase 3) → 356.80 s** (**-79.9 s / -18.3% vs Phase 3; -376.8 s / -51.4% / 2.06× vs baseline**); wall **187.6 s → 111.86 s → 91.73 s (2.05×)**; longest import chain **~126 s → 57.34 s → 34.36 s (3.67× vs baseline!)**; warm (1,860 hits) **512 ms**; **0 errors, 0 `"start over"`, 0 `"not kept"`**; `target/k1-cache` **369 MB / 4,018 files**.
    - Phase deltas (Phase 3 → Phase 4): `elaborate` **116.42 s → 86.99 s (-25.3%)**, `tactic:omega` **50.33 s → 22.97 s (-54.4%; 5.53× vs baseline)**, `tactic:ground` **40.39 s → 27.50 s (-31.9%)**, `tactic:read` **16.38 s → 8.82 s (-46.2%; 2.12× vs baseline)**, `kernel:declarations` **95.13 s → 92.07 s**, `kernel:questions` **15.89 s → 15.62 s**.
    - `scripts/perf audit` cliffs (Phase 3 → Phase 4): decls `>= 1,000 ms` **25 (56.96 s) → 8 (11.60 s, -79.6%)**; decls `>= 500 ms` **71 (88.85 s) → 43 (34.57 s, -61.1%)**; slowest decl in library **13.72 s → 1.75 s** (`40.91 s` at baseline); non-step anomalies **11 (14.08 s) → 3 (2.05 s, -85.4%)**; real-world wins: `SysCall::no_trap_flag` **14.6 s → 73.7 ms (198.6×)**, `Native::Spread::times_words_right` **2.37 s → 42.2 ms (56.1×)**, `Native::Spread::times_long_right` **2.38 s → 112.3 ms (21.2×)**, `Elf::Raw::check_sym_names_u64_iff` **8.31 s → 464.8 ms (17.9×)**, `Elf::read_pie_program_with_notes_for_implies_raw_deep` **2.96 s → 240.0 ms (12.3×)**, `pass::native` **1.13 s → 204.4 ms (5.5×; `tactic:read` 10.4×)**.
  - **Scoreboard (`heather-k1-bench --suite micro,scale,projects --table --limit 150`, stdlib ready 0.07 s)**: `elab/ifs with mut + word` **98.9 → 8.5 ms (11.6×, 591 steps/n, OK)**, `tactics/rw below binder` **128.6 → 12.1 ms (10.6×, OK)**, `tactics/positivity quotients` **110.0 → 21.1 ms (5.2×, OK)**, `elab/deep ctx bind_some` **64.3 ms QUAD → 10.5 ms OK (6.1×)**, `dag/rw let-chain` **2.0 ms SUPERLIN → 1.2 ms OK**, `omega/instance fn hyps` **27.6 → 2.5 ms (11.0×, 230 steps/n, OK)**, `omega/distinct bitvec atoms` **236.3 → 11.8 ms (20.0×, OK)**, `elab/conversion unary elimnat` **690 µs (`31 steps/n`, OK)**, `elab/plain defs` **7.5 µs/decl (OK)**.
  - **Verification**: `scripts/test --library` (0 errors, `heather fmt --check lib`, 5 python script tests), `scripts/test --lints`, `heather-elab-v2-arena` (341 passed, 0 failed), `heather-k1-arena`, `heather-k1-tactics` + `heather-k1-omega` + `heather-k1-bench` (142 passed), `heather-k1-cli` (`cli` 23/23, `front_door` 15/15, `calls` 7/7, `native_read` 9/9, `objects` 23/23), `heather-k1-modules` (`--lib`, `project` 85/85, `receipts`, `editor_incremental`, `test_theorem`, `client_restart`, `remembered` 3/3), and `scripts/kernel-damage --fast --base origin/master --count 25000` (22,523 damaged decls, 0 contradictions).
- **Post-merge CI fixes + Broad Narrow-Part Measurement Sweep (`master`, `1504c6b0`..HEAD)**:
  - Fixed all five pre-existing `origin/master` CI failures + the 3 new `sound_deep` `native_reads_back` failures (`b80ecba1`..`77cb81b1`): deterministic `HashMap` in `k1-cli` (`no_randomly_seeded_tables`), library-open trace scoping (`a_program_with_a_vector_gets_memory_by_itself`), DAG-memoized `CompactCtx` + O(1) structural `Simp::infer_fast`/`infer_known` in `k1-tactics` (`grind, 16` **80,857 → 6,319 kernel steps, 12.8×**, `growth` 48/48 passing), `word_stop` small-kernel fuel fix (`the_rest_of_std_in_the_small_kernel`), and full `read_back` 5/5 passing (`std`, `x86`, `k1`, `forms`, and all 10,060 `native` statements).
  - Added 9 coarse `elab:*` sub-phase trace probes (`lift`, `instances`, `loops`, `decreases`, `inductive`, `finish`, `retry_forward`, `retry_certain`, `retry_kept`) + `scripts/perf audit` `elab:*` display, and expanded `heather-k1-bench` to **63 narrow-part benchmarks** (21 pure-Rust microbenchmarks, 36 end-to-end scaling cases, 6 multi-module projects).
  - **Fresh full-library cold run** (post-`5c053af0`, 1,863 files / 59,134 decls + 70 tests, clean cold): **393.53 s** non-wait CPU (**390.42 s** module CPU, **100.30 s** wall, **36.06 s** longest chain, **598.8 ms** warm — `0.44 s` `read receipts` + `0.43 s` `read files` — `target/k1-cache` **374 MB / 4,025 files**, 0 errors).
  - **High-signal breadth findings**:
    1. `elab:lift` (`lift.rs`) alone is **10.84 s** (**60.9% of all `export`**, vs `6.97 s` for `bridge.rs::export`!).
    2. `elab:instances` (`3.97 s`, `15.6 µs/call`), `elab:loops` (`1.44 s`), `elab:decreases` (`1.06 s`), `elab:inductive` (`0.62 s`), `elab:retry_*` (`0.69 s` own / `4.4 s` inclusive), and `elab:finish` (`0.31 s`, `5.4 µs/call`) are all measured; core `elaborate` is **95.59 s** (of which `44.50 s` runs inside `match` arms, while pattern-matrix compilation itself is `8.6 µs/ctor` linear).
    3. `scripts/perf audit` flags **79 silent `[NEAR-GAS!]` elab cliffs (`>= 2M` steps) = 33.25 s** (10+ hitting 10M–15M steps with `4–92 ms` kernel time) and `Native::Owning::Outline::step_right` (**2.21 s**, `kern 3.5 ms`, `2.1 µs/step` non-step Rust loop in `ground`) as the #1 slowest declaration in the library.
    4. Narrow-part microbenchmarks expose: `elab/decreases wf recursion` (**328 ms at `n=16`, `20.5 ms/arm`, `13.3 KB/arm`, slope `1.79`**), `elab/while loop state` (**50.2 ms at `n=16`, `3.1 ms/var`**), `tactics/omega div+mod` (**`CLIFF` at `n=32`, `10.6 KB/term`**), `tactics/rw flat chain` (**173.9 µs/step slope `1.56`** vs bare `k1-tactics::Simp::rw` **18.4 µs/step slope `1.03` — 9.4× elaborator wrapper tax**), `tactics/simp rules` (**slope `1.81 QUAD`**), `Simp::grind` (**linear `48.3 µs/eq` up to `n=24`, hard-capped at 32 BFS nodes**), and `proj/*` spending **27–44%** in `write cache` even though raw `k1-store` runs at **1,213 MB/s** (`0.10 µs/decl`) and `wire_v2` at **585 MB/s** (`0.16 µs/decl`).
- **Phase 5 landed (`#3` NEAR-GAS cliffs + `#1` safe-Rust bytecode VM + `#2` packed cache/receipts & flat `InternTable`/`Prefix::occupied`/`CachedCalling` + `#8` arena-native `k1-omega` & zero-`k1::Expr` `QuestionPool` `ask.rs`)** on `perf/near-gas-and-vm` (`60ac3515`..`4c010ffd`), keeping `crates/k1` untouched:
  - **`#3` NEAR-GAS cliffs (`60ac3515`)**: capped speculative `fit`/symmetry trials and pruned contradicted `ground` bounds; silent elab cliffs (`>= 2M` steps) dropped **79 decls (33.25 s) → 65 decls (23.48 s, -29.4%)**.
  - **`#1` Safe-Rust call-by-need stack bytecode VM (`a8b6ec3e`, `5e93809f`, `83b03d9c`)**: added `crates/k1-arena/src/vm.rs` with inline `FastCall`/`BranchRec`/`StructProj`/`Apply`, head-strict argument emission, compile-time LICM, deferred `MakeLazyAst`/`vm_open_code`, in-place `TAG_PLUS` collapse (`gather_vm_nat`/`PLUS_EXACT`, preserving `whnf(Succ(0)) == Succ(0)` and linear `growth` scaling), and transaction-scoped `WordOp::Zip` gate/`call_memo`/`divmod_memo`. `kernel/closed bitvec loop` dropped **58.0 → 22.6 ms (2.57×)** (`95 → 30 steps/n`); `kernel:declarations` **97.52 → 85.66 s (-12.2%)**.
  - **`#2` Packed receipts, 2-tier packed segment store, and flat arena/import tables (`23744396`, `9d118338`, `fa78392b`, `4a18fa06`)**: packed `idx`+`tail` receipts with inline registry deltas, 2-tier `seg-hot`/`seg-cold` packs with `heather gc` (**4,025 → 28 cache files, 143× fewer**, `367 MB`), lazy catalog/trie, flat boxed `InternTable` with leaf caches & backward-shift rewind, `O(1)` `Prefix::occupied` bitset, `CanonNode` metadata, and shared `CachedCalling`. Warm full-library check dropped **598.8 → 407.8 ms median (398.2 ms best, -32%)**; `proj/chain` root edit **85.1 → 60.9 ms (-28%)**; `index imports` **3.36 → 2.09 s**; `Arena::copy` **15.0 → 9.1 µs**; `checkpoint+rewind` **477 → 266 ns**.
  - **`#8` Retire `k1::Expr` round-trips across `elab-v2-arena`/`k1-omega`/`ask.rs` (`d6d3475c`, `947ed8c2`, `4c010ffd`)**: native `Local` tactic dispatch (`ordered_linarith`, `relation_ring`, `decide::proof_by_test`), shared `domains()` memo + `self.sent` guard (`!has_univ_params()`), `Arc<Rule>` cache, `k1-nat::Within::{aux_id, path_id}`, arena-generic `k1-omega::TermArena`/`prove_in`/`prove_large_in` wired directly onto `solve::Arena` (`Elf::Raw::eq_bytes_take8_at` **731.9 → 229.0 ms / 3.20×**; `micro/k1-omega shared DAG` **1.6 ms → 693 µs / 2.35×**; `tactic:omega` **28.65 → 16.70 s / -41.7%**), and zero-`k1::Expr` `kernel:questions` via flat hash-consed `QuestionPool` + `k1_arena::Arena::{evaluate_with, agree_with, matching_with}` (`native::optimize::standard` **16.3 → 8.60 s / 1.90×**, `other` drop cost **538 → 90–100 ms / 5.4×**, `tactics/rw flat chain` **11.1 → 5.0 ms / 2.22×**, `tactics/simp rules` **9.9 → 3.7 ms / 2.68×**).
  - **Measured full library (`scripts/test --library`, 1,872 files / 59,602 decls + 70 tests, clean cold `rm -rf target/k1-cache`)**:
    - Worker CPU: **390.85 s (`9ced6fcd`) → 339.42 s** (`338.95 s` modules, **341.07 s** audit non-wait CPU — **`-51.4 s` / `-13.2%`** despite `+9` files / `+468` decls); cold wall **100.31 → 87.51 s (-12.8%)**; longest import chain **34.41 s**; warm median **407.8 ms (398.2 ms best)**; `target/k1-cache` **367 MB / 28 files**; **0 errors, 0 `"start over"`, 0 `"not kept"`**.
  - **Verification**: `scripts/test --library` (0 errors, `heather fmt --check lib`, 5 python script suites), `cargo clippy -D warnings` on all 7 touched crates, `heather-k1-arena` (221/221), `heather-elab-v2-arena --lib --test tactics` (113/113), `heather-k1-nat` + `heather-k1-omega` (98/98), `heather-k1-tactics` (41/41), `heather-k1-cli --test ground` (10/10), `heather-k1-modules` (`--lib --test project --test receipts --test editor_incremental` 140/140 + `remembered` 3/3 `Arena::doubts` differential VM vs NbE across `std`/`x86`/`k1`/`native`), `heather-k1-corpus` (`damage` 19/19 + `growth` 48/48), `scripts/kernel-mutants --kind chosen --jobs 3 vm.rs` (**6 caught, 0 missed, 0 compile errors**), and `scripts/kernel-damage --fast --base origin/master --count 25000` (**22,472 damaged decls, 0 contradictions**; 10 accepted now that were too slow before).
- **Merged to `master` (`1ab363b1`, 1,877 files / 59,821 decls + 70 tests, incl. resource/linear commits `a40cdbc7..718dfee3`)**: clean cold `372.52 s` worker CPU (`96.34 s` wall, `37.55 s` longest chain, `~408 ms` warm) vs `1.49 s` parse (250× gap), split evenly across four pillars: **Kernel `112.33 s` (30.2%, 2.21B steps @ 46.1 ns/step)**, **Elaborator `110.24 s` (29.6%, 1.41B steps @ 120.2 ns/step)**, **Cross-Module & Cache `81.32 s` (21.8%, 2.74M imports across 1,877 arenas)**, and **Tactics `70.65 s` (19.0%)**.
- Full data-design blueprint, Phase 5 results, and 4-pillar Waves A–D path to 100×–1000× (`~3–6 CPU-s` cold / `~1–2 s` wall / `~15–30 ms` warm) live in [performance-architecture.md §10](../docs/performance-architecture.md#10-path-to-100-1000-four-pillar-data-design-architecture-waves-ad).

- **Wave A1, first pass on `perf/100x-wave-a`**. The branch baseline was `6c3d8eedb`, with the same checker as `master` at `1ab363b1`. The three added cases in `881705b8d` also run on that checker. In five alternating pairs, elaboration steps per unit at the largest size were stable.

  | Scale case | Size | Before | After |
  | --- | ---: | ---: | ---: |
  | `ground/postponed match args` | 32 constructors | 5,807 | 2,089 |
  | `ground/wide record projection` | 32 fields | 2,070 | 1,523 |
  | `ground/rules in wide context` | 64 equations | 714 | 471 |

  - In `operations_drawn`, `ground` calls dropped from 160 to 80. The library profiles put `Native::Owning::Outline::step_right` at 994,605 → 244,424 elaboration steps. In separate `scripts/perf why` traces, 52 discarded attempts (93–94% of the original time) fell to zero. The final diagnostic still shows the goal and hypotheses when inference fails.
  - `Reads::maskField` fell from 6.78M to 3.46M elaboration steps, `Head::withSeg` from 4.20M to 2.11M and `Sound::spent` from 6.78M to 4.77M. Watch for extra work in the early search. `Reads::one_lost` rose from 38k to 140k steps and `Rows::featured` from 1.70M to 1.94M.
  - The updated checker accepted 59,831 declarations and 70 tests in 1,877 files, with 83 cache hits and no module restarts or rejected cache entries. Builds ran concurrently and the baseline had no hits. Repeat the cold timing comparison on an idle machine before claiming a change to the 27.94 s baseline.
  - The release tests passed for `heather-elab-v2-arena --lib --test tactics` (114/114) and `heather-k1-cli --test ground` (11/11). Fast-kernel replay of `lib/std/tactic/ground/tests.hthr` finished all 1,548 entries with zero axioms. The two existing `omega` benchmark limits were unchanged at 64 bounds in the linear chain and 32 terms in division and remainder.

### Wave A follow-up, 2027-01-01

The cold comparison point in this four-core workspace is `f51f8db12`. With a new cache the checker accepted 59,831 declarations and 70 tests in 1,877 files. `scripts/perf audit` reported 1,161.54 seconds of CPU time and 295.55 seconds elapsed. Of that work, `ground` took 42.41 worker seconds across 5,231 calls. Compare runs on the same machine.

The VM in `d8838141e` keeps the rows of a partially applied function across calls. `fibonacci` now takes 68,365 kernel steps. Both `a_let_is_computed_once` and `working_examples_check` passed in release mode. The fast-kernel tests passed (224 passed, 2 ignored), including small-kernel and NbE comparisons on partial applications.

The next cold check covered the same files and declarations. Other builds ran alongside it, so compare step counts only. The 127 focused elaborator tests and 67 CLI tests passed, including all 35 diagnostics.

- A1 (`0cd9ee796`) indexes long queues of facts and equations. It tries a shared input to repeated equality tests and checks the context first when comparing two records might force all their fields. `Reads::one_lost` went from 139,872 to 38,204 elaborator steps, `Head::withSeg` from 2,110,040 to 526,729 and `Reads::maskField` from 3,457,615 to 987,030. The 80-equation test checks a true and a false conclusion.
- A2 (`c1bb5685d`) shares repeated intermediate clauses in the solver. The proof still goes through the library checker. The [damage test](../crates/k1-corpus/tests/bv_certificates.rs) passed.
- A3 (`de5a724c1`) tries just the first guard before collecting the remaining hypotheses for a recursive call. The [32-arm example](../issues/repeated-decrease-below-guards.md) now checks and `a011e6471` includes it in the scale benchmark. The CLI test also needs a later guard, and rejects a call that doesn't decrease.
- A4 keeps the environment of open bytecode calls (`01a5e2146`), shares a recursive call with the branch returning it (`6c203acce`), collects dead thunks and values in long reductions (`97962d55b`) and reads wide operands in place (`cc3b31ac1`). The [trust table](../docs/trust-base.md) describes the checks. The full fast-kernel test run passed 234 tests with two ignored.

### Wave A library check after the world proofs

Against `f51f8db12` on this host, a cold run after `fc0670138` with the new decrease proof walk checked 59,885 declarations and 70 tests in 1,877 files, with no cache hits. The number of declarations over the audit's near-gas threshold fell from seven to zero. The counts below include work in declarations reported by the profiler.

| Measure | Before | After |
| --- | ---: | ---: |
| Elaboration steps | 1,413,097,621 | 1,287,233,090 |
| Kernel steps | 2,210,199,723 | 1,604,372,265 |
| Worker seconds in `elab lift` | 31.76 | 9.88 |
| Worker seconds in `ground` | 42.41 | 50.39 |
| Worker seconds overall | 1,161.54 | 1,213.98 |
| Elapsed seconds | 295.55 | 310.95 |

Steps fell by 8.9% in elaboration and 27.4% in the kernel. The run took 5.2% longer. Import and cache phases also took longer, so repeat the comparison with both binaries on an idle machine before drawing conclusions about time.

- A1 now evaluates the selected arm before its unused arguments. Four [alternating function examples](../issues/ground-functions-as-arms.md) check. `Sound::spent` fell from 4,770,650 to 1,522,134 elaboration steps. `Address::vsib_sound` grew from 42,354 to 124,489 kernel steps and needs attention.
- A2 packs the used slots of bit-vector certificates (`c5ec0ac94`) and bounds how deeply one proof can include another (`f989f3b79`). `Native::bytes_sum` fell from 49,993,230 to 15,498,908 kernel steps and `Native::turned_compare` from 30,877,302 to 8,647,831. The [256-bit carry](../issues/bv-decide-literal-cost.md) checks in 55,976,243 steps. The damaged-certificate tests still reject bad lines and maps.
- A3 skips repeated normalization while lifting proofs, bounds failed argument comparisons and projects the loop state once. `Native::product64` fell from 17.88 million to 81,129 elaboration steps and `Native::Spread::halves_right` from 10,049,723 to 288,629. The small-kernel test for the [rest of std](../issues/small-kernel-world-budget.md) passed with the same limits and list after `1de7ace82` and `fc0670138`. A separate native comparison checked 96 generated paste inputs including empty files, blank lines and missing final newlines.
- A4 avoids induction hypotheses unused by a branch (`f66f4bb42`), skips zero limbs where a gate permits it (`d99e4393e`) and limits speculative evaluation of open arguments in queries (`39d92ea0a`). `Native::Spread::down64` takes 11,811,514 kernel steps and `upper_half` 11,817,034. Both were over 14.5 million. The fast-kernel tests passed (238 passed, two ignored). Tests compare the VM with NbE and the small kernel.

### Wave A checks through `6700d1ed8`

- A1 now checks the goal again before diagnosing a failed `ground` proof. The focused CLI run passed all 71 tests, including the 35 diagnostics. The larger [arm examples](../issues/ground-functions-as-arms.md) replayed in both kernels. The full ground file replayed with no axioms in the fast kernel.
- A3 reuses a checked decrease only after comparing the goal and the part of the context on which its proof depends. The [64-arm case](../issues/repeated-decrease-below-guards.md) took 383,260 elaboration steps and 132,258 kernel steps at `e2877f891`. The 96-arm case checked. A [nested test](../issues/nested-guard-proof-in-decrease.md) can use an earlier branch proof. Both incorrect calls on the unchanged argument still fail at `n = 1`.
- A4 caught all 29 chosen arena mutations at `cc3b31ac1`. The first 100,000 attempts with `scripts/kernel-damage --fast` compared the arena kernel through `39d92ea0a` with `1ab363b1e600` on the same wire input. After retries up to 200 million steps, both accepted 9,934 mutations and both refused 80,122. Seven of the 90,063 mutations still hit limits in both versions. The small kernel reached its depth limit on five of those and ran out of fuel on two even at 300 million steps. Those seven give no verdict.

### Direct propagation and a VM loop

In `d78460f5f`, short lists of hints use the propagation theorem directly. The [width sweep](../issues/bv-decide-literal-cost.md) shows 10,490,609 kernel steps on the 192-bit carry and 55,641,038 at 256 bits. Longer paths still use the tree. The two corpus tests and all 66 elaborator unit tests passed.

The VM in `8a55ad4df` recognizes a tail call by its bytecode and keeps the delayed arguments. With the machine otherwise idle, six alternating pairs of release builds measured 50.54 ms before and 40.16 ms after for the kernel phase of `kernel/closed bitvec loop` at 16,384 iterations. Both used 472,916 kernel steps. Eight pairs with the switch in the same experimental binary gave 54.38 ms and 36.75 ms. These are medians. The arena suite passed 240 tests with two ignored. The [trust table](../docs/trust-base.md) describes the exact guard.

A repeat of the cold `f51f8db12` check on 2027-01-01 took 321.37 seconds. An experiment reducing all speculative argument comparisons to 20,000 steps left one unfilled field in `Sha256Blocks::turn` and sent `OneByte::encodes_row8x` to 47.9 million steps. Both check with the earlier 250,000 steps for a comparison. Discard that experiment when comparing full runs.

### Sharing in arithmetic and open terms

- In `d969b3c3a`, proving that 22 nested calls to `twice` preserve an inequality costs 4,159 elaborator steps, down from 75,517,911. The [measurements and replay instructions](../issues/ground-shared-sums.md) cover division, remainders and hypotheses too. Both kernels here and on master replayed all three new files (908, 920 and 910 entries).
- At `100e51f13`, retryable comparisons get smaller budgets only for an open lambda or two pending equalities with holes. A cold check of 1,877 files passed (59,893 declarations and 70 tests, zero hits). The near-limit count went from seven to zero. The elaborator took 1,253,054,893 steps and the kernel 1,588,847,043, down 11.3% and 28.1% from `f51f8db12`. This run overlapped other jobs, so compare step counts only.
- In `6e09e2e8f`, the ground tactic keeps exposed propositions and skips terms without blocked calls. Checking six files from `x86/Proofs/Encode` and the ground examples gave 1,204 common names. For the 1,003 with the same number of attempts and the same kernel counts, elaboration fell from 34,664,963 to 32,477,610 steps. `Sound::spent` fell from 671,514 to 517,889.
- In `5a9f667b0`, supplying the known types of the two fields of an ordinary pair takes the 64-variable loop from 662,367 to 387,059 elaborator steps. Both runs took 67,568 kernel steps. Local constructors that take one type or reverse the field types use ordinary inference. All 140 focused tests passed.

### Costs of checking bit vectors

In `fbc195f6f`, a long refutation can use the remaining conflict budget to try the high bits of each line first. The [carry sweep](../issues/bv-decide-literal-cost.md) went from 47,058,076 to 3,538,637 kernel steps at 128 bits across Wave A. The growth test checks the doubling ratios again. At 256 bits, changing the search order took the cost from 55,641,038 to 10,774,316.

With and without the second search, the same 150 declarations in `ones`, `single`, `together` and `recipe_right` checked. Across all attempts the kernel went from 92,820,452 to 87,156,672 steps. `Native::bytes_sum` fell from 14,779,139 to 9,116,785 in two attempts instead of three. `Native::Spread::compare_recipe_right` still took 19,919,479.

In `fe66d7bf6`, compact imports learn the names of all three helpers for direct propagation. Without them the debug build failed `guard_supports_generic_instantiations` in an imported proof. The damaged-certificate test also checks the inventory in release builds.

In `54dfd580c`, shifting both operands of AND, OR or XOR by the same word can use one shift. The 64-bit XOR example went from exceeding 100 million kernel steps to 5,605. The small kernel and the checker in Lean both accepted all four new lemmas. All 63 width and operation combinations checked in the fast kernel. Three false goals with different counts, directions or sign handling gave counterexamples. On the four native files above, `compare_recipe_right` still took 19,919,479 steps.

In `69cc305d2` a goal about equal words can use the equalities that justified the rewrites on both sides. The XOR proof now takes 505 steps in the fast kernel and 1,146 in the small kernel, which ran out after five million on the circuit proof. All 63 examples with an eight-bit count replayed in the small kernel in at most 590 steps each. The checker in Lean accepted the common-result lemma and all three examples with 64-bit operands and count. All 11 tests in the focused release run passed, including the false goals, the damaged certificates and the growth checks.

In `4d955e246` and `2ccba9ac7`, the [PSHUFD proofs](../lib/native/machine/lanes/together.hthr) use what the instruction does to a lane. The small kernel checks the bound on the lane index by a quotient and remainder proof for 128 divided by 32. Rechecking the sources at `54dfd580c` and the changed files with the same executable gave these totals, counting all attempts.

| What was checked | Kernel steps before | After, including `shuffled_lane` |
| --- | ---: | ---: |
| `down64`, `down32`, `upper_half` | 24,558,178 | 30,323 |
| All four native files (150 declarations plus the new lemma) | 87,146,187 | 62,627,267 |

All 20 lane files checked. On a focused replay the small kernel and the checker in Lean accepted all five declarations, including `Down` and the helper, with the imports supplied separately. The small kernel took 511,420 steps on `down64` and 99,790 on `down32`.

In `e946c1eee`, four examples now have to pass the normal reference check. The [std replay](../crates/k1-cli/tests/library.rs) passed with 16,957 declarations and 437 unfinished names, all on the shortened list of 455. The four used at most 2,864,274 steps apiece in a separate replay. The list keeps a margin below the five-million-step limit.

### Sharing and kernel comparisons

- After `1d2549d23` a batch handed to the small kernel retains shared subterms across declarations. At 32 mutable variables the [loop benchmark](../issues/small-kernel-repeats-shared-terms.md) fell from 11,366,400 to 3,629,019 small-kernel steps. The elaborator and arena kernel counts and the encoded size stayed the same. All 50 growth cases passed. The new test caught the chosen mutation that returned one root's expression for a different root.
- The VM through `8a55ad4df` was compared with `1ab363b1e600` on two consecutive runs of 100,000 mutation attempts. Of 180,032 changed declarations, both accepted 19,614 and both refused 160,410 after retries up to 200 million steps. Both hit limits on eight. A mutation can preserve a theorem, so agreement on the decision is what counts. These runs predate the change to the exporter.

### Cold check during the lane changes

With the word-equality shortcut and the initial lane proofs, `scripts/test --library` checked 59,901 declarations and 70 tests across 1,877 files with zero hits. The audit found no near-limit declarations. Compared with `f51f8db12` on the same machine, total elaborator steps went from 1,413,080,498 to 1,246,138,839 and kernel steps from 2,210,179,475 to 1,554,614,917. This run overlapped other tests. It predates the explicit quotient proof in `2ccba9ac7`.

### Choosing an arm before comparing applications

In `d80957a85`, the fast kernel takes one step of a match on a known constructor without recursive fields. This can avoid comparing unused cases and computing a shared result. Checking identical wire proofs for `Native::begins_system_below` and `Native::main_ok_system_below` took 11,148,002 kernel steps before the change and 11,704 after it. Six additional tests of the same property on individual functions took 23,462,874 and 5,004.

The corresponding `scripts/perf why` trace for `Native::main_ok_system_below` in `lib/native/machine/main/elf.hthr` went from 6,421,331 elaborator steps and 15,271,596 kernel steps to 130,527 and 66,964 for the proof. The latter run also checked the statement twice (1,149 and 141 steps each). The [comparison tests](../crates/k1-arena/tests/agree.rs) ask both kernels to distinguish the arms, fields, indices and arguments applied to the result.

### Equations waiting on a hole

In `Shelves::wrote` in `lib/std/memory/heap/shelves.hthr`, the elaborator kept adding watches for identical pairs of terms. In an instrumented run, looking for an active copy in the last eight equations cut the elaborator cost from 7,312,527 to 768,588 steps and the fast-kernel cost from 568,366 to 110,222. The latter depends on the term the elaborator produces. Matching just the last equation still took 7,054,613 elaborator steps.

In `d0f950f3e`, the terms, scope, proof flag, assignments and choice of holes to watch must agree. An equation with a diagnostic of its own stays separate. Rollback undoes both the equation and its watches. The two new tests check when to share and which assignments must wake a comparison. The release run passed all 149 elaborator tests in the library, `proof_terms`, `tactics` and `defer_and_resources`.

### Regressions during Wave A

The [extra comparison of the VM and the ordinary evaluator](../issues/native-remembered-memory.md) in the native replay tried to unfold an open product once for every predecessor of a 64-bit number. A four-worker run failed at 9,165 MiB. With `f64b64317` the comparison can first check the arguments of the suspended applications and Nat eliminations. The two-worker probe of all 46,687 linked native declarations used 2,014 MiB and finished all 1,200,508 VM comparisons. No ordinary checking rule or resource limit changed.

At `fedc95fe3`, two [rewrites with a conjunction](../issues/ground-after-shallow-rewrite.md) failed after passing at the Wave A starting point `f51f8db12`. The tactic had used up its first allowance on an equation. That trial never saw the pair that would prove the goal. Both pass again after `bb05242f2`.

At `fedc95fe3`, checking a [shared bit-vector sum](../issues/bv-shared-sum.md) with 12 doublings took 346,315 fast-kernel steps. Checking the identical proof with the fast kernel from `1ab363b1e600` took 15,025. With `bc033af81` the same proof took 13,571. The [tree test](../crates/k1-arena/tests/vm.rs) checks the cost at depth 12 and asks both kernels about calls at two different positions.

### 🔴 ALSO FAILING ON MASTER

On `1ab363b1e600165c73351bb27f336e1a42542938`, 9 of 10 [complement and subtraction proofs](../issues/bv-decide-literal-cost.md) took more than 5,000,000 steps in the small kernel. Normal checking passed all ten. The reduced `Native::Spread::halves_lanes` probe reached the small kernel's limit on 1 of 327 declarations even at 100,000,000 steps. The fast-kernel memory failure above was specific to Wave A.

The [unsaved import](../issues/editor-overlay-stamp.md) in the editor reproduced on `1ab363b1e600165c73351bb27f336e1a42542938` in one of two trials with a fresh helper and one of one with its timestamp one minute old. The separate slow-file edit reached the final error on master (one of one).

With the reference kernel at `1ab363b1e600165c73351bb27f336e1a42542938`, [repeated doubling](../issues/bv-shared-sum.md) exceeded the 5,000,000-step per-proof allowance in 7 of 7 cases. The branch at `fedc95fe3` exceeded it in 6 of 7. All passed the usual fast check on both branches.

On `1ab363b1e600165c73351bb27f336e1a42542938`, the two [conjunction examples](../issues/ground-after-shallow-rewrite.md) both reached the depth limit (2 of 2). Replaying the proof of `given_after_rewrite` from `f51f8db12` in the small kernel on that master exhausted 100 million steps in 1 of 894 entries. With `Succ(up(k))` in place of `up(k) + 1`, all 894 checked.

The full workspace run started at `881705b8dac1` with 1,599 passes, 44 failures and 11 ignored tests. Of those 44, 43 failed by name in [CI on master at `1ab363b1e600`](https://github.com/MinusGix/heather/actions/runs/53068742953). A clean rerun at that commit reproduced the remaining failure (1 of 1 selected tests). [The same 13 world proofs](../issues/small-kernel-world-budget.md) were absent from the recorded list of unfinished declarations. Four Clippy warnings were also reproduced on master with Rust 1.100.1.

Before `d8838141e`, the branch passed 34 of 35 CLI diagnostics. In a clean checkout of `master` at `1ab363b1e600`, the focused rerun failed 1 of 1 tests. [The Fibonacci example](../issues/kernel-remembers-values-by-their-variables.md) in `a_let_is_computed_once` exhausted the kernel budget on both. Separately, reference-kernel replay hit its default limit on the same two [listed exceptions](../crates/k1-cli/tests/unfinished/std.txt), `large_constants` and `numbers_multiply` (2 of 1,532 entries on that master and 2 of 1,565 on the branch).

The same master at `1ab363b1e600165c73351bb27f336e1a42542938` failed the focused native paste test (1 of 1, overflow), the chosen mutant inventory (1 of 1, stale source match), the extended carry at 256 bits (1 of 1), the 32- and 64-arm recursion checks (1 of 1 at each size), an absent list element (1 of 5 sizes), four alternating function examples (4 of 4), the nested decrease (1 of 3) and the 96- and 128-arm cases (2 of 2). The 128-arm input still reaches the parser nesting limit on both versions before elaboration. The [failure log](../docs/infrastructure/master-failures.json) and [CI run](https://github.com/MinusGix/heather/actions/runs/53068742953) record the cases. The native paste test is one of the 44 above.

Two of three [pair fields defined by elimination](../issues/pair-field-by-elimination.md) failed on master `1ab363b1e600165c73351bb27f336e1a42542938`, as did both cases using an empty type (2 of 2). The first [reversed equation benchmark](../issues/ground-equalities-in-reverse.md) reached the existing 256-parameter limit at 128 links (1 of 2 sizes). Its largest size is now 96.

In the [shared sums](../issues/ground-shared-sums.md) probes on `1ab363b1e600165c73351bb27f336e1a42542938`, the small kernel hit the limit in 1 of 3 initial cases, 2 of 4 with an extra input, 9 of 908 entries in the mixed file before the proof change, 3 of 9 division and remainder cases and 3 of 6 with hypotheses. The [wide loop](../issues/small-kernel-repeats-shared-terms.md) also failed 1 of 1 new growth probes on that commit. The small kernel checked all four declarations, but its step count grew 5.5× from 16 to 32 variables.

Separately, on the eight inconclusive mutations above, the reference kernel reached its depth bound on five. For the remaining three (88895, 90048, 123425), the reference kernel and the fast kernels from this branch and `1ab363b1e600165c73351bb27f336e1a42542938` all stopped even with one billion steps apiece. These synthetic inputs are outside the workspace test counts.

## Remaining
- **Wave A — Algorithmic Cliffs (`372 s → ~220 s`)**:
  - **A1 (`tactic:ground`, 27.94 s at baseline)**. Profile `x86::Proofs::Encode` after the [equality graph and watch lists](../docs/tactics/ground-design.md). Check how often rule matching, witness search and arithmetic restart on the same terms.
  - **A2 (`bv_decide`)**. Measure certificate checking after sharing, packing and bounding references. Compare the cost of short chains with the remaining tree lookups on wide clauses.
  - **A3 (lifting and loops)**. Measure the remaining costs of applying library functions to loop states. Check the speculative argument budget against all library clients. Repeat the cold audit of near-limit declarations.
  - **A4 (VM)**. Compare the cost of tail calls with ordinary bytecode while keeping the same fuel accounting, collection safety and behavior on open terms. Repeat the differential tests on the final kernel.
- **Wave B — Shared Immutable `World` Slab & Sub-30ms Warm Check (`~220 s → ~145 s`, warm `408 ms → ~20 ms`)**: `GlobalId(ModId, LocalId)` over immutable `Arc<CheckedModule>` slabs (retiring `kernel:imports` `20.5 s` + `load imports` `14.8 s` + `other` `11.9 s` + `plan` `7.2 s`), zero-copy mmap slab store ([[importers-open-to-see-that-nothing-changed]], [[declaration-slice-replay]]), single manifest warm check.
- **Wave C — Unified Closure-NbE Elaborator & De Bruijn Levels (`~145 s → ~55 s`)**: replace `solve/reduce.rs` copy-on-substitute (`120 ns/step`) with closure NbE (`Val::Meta`) sharing `World` nodes, retire `ask.rs` (`kernel:questions` `17.4 s`) & `bridge.rs::export` (`6.8 s`), use de Bruijn levels (`dag/elab let-chain` `QUAD → O(n)`).
- **Wave D — Reflective Tactics & Native-Compiled Closed Reduction (`~55 s → ~3–8 s`, 100×+ vs baseline)**: reflective Farkas `omega`/`linarith` (removing `div+mod` and `linear chain` `CLIFF`s), reflective `ring`, arena-native `k1-tactics` (`rw`/`simp`/`grind`), and native x86-64 compilation of closed kernel `Def`s / reflection checkers (via `lib/native` or Cranelift, differentially verified via `Arena::doubts`).
- **Phase 6 (Self-hosted verified VM/compiler)**: formalize and prove the bytecode/native evaluator in Heather (`lib/k1/vm/`) and compile it via `lib/native`.

## Migration
- [x] Phase 0: Fast scaling & cost-per-unit microbenchmark suite (`micro`, `scale`, `projects`) and architecture blueprint ([performance-architecture.md](../docs/performance-architecture.md))
- [x] Phase 1: `omega` DAG memoization, unary `ElimNat` elimination + `evaluate_nat` + loud warning tripwire, relevance slicing
- [x] Phase 2: Direct arena-to-wire export, precomputed segment/registry metadata, O(1) slot cursor, cached `#nat`/`#acc` preludes, opaque `CheckedEntry` direct cross-arena transfer & `Speller` elision, and `add_step`/`mul_stuck`/`pow2` unary shortcuts
- [x] Phase 3 (Waves 3A–3C): Retire `k1::Draft` mirror via `KernelEnv`/`ArenaEnv` + atomic `k1-arena` batch checking; optimize `lift.rs` & `bridge.rs`; dense bitsets in `age_pairs_and_brings`, single-pass `encode_def_and_sig`, deduplicated `reads_stamp`, and unscoped canonical `asked` cleanup (**632.0 s → 436.7 s CPU**, `write cache` **3.09×**, `copy for tactics` **0.00 s**)
- [x] Phase 4 (Cliff Sweep + Pillar 5 Waves E1–E3): `scripts/perf audit` + `HEATHER_WARN_BURN=1`, silent-`GAS`/unary `ElimNat`/`plainer`/shallow `ground`/`omega` cliff fixes, plus elaborator simplification (**436.7 s → 356.8 s CPU / 2.06× vs baseline**, longest chain **34.36 s / 3.67×**, decls `>= 1s` **25 → 8**)
- [x] Post-merge CI fixes + Broad Narrow-Part Measurement Sweep: fixed all 5 `origin/master` CI failures + 3 `sound_deep` `native_reads_back` statements, added 9 `elab:*` sub-phase probes, expanded `heather-k1-bench` to 63 narrow-part benchmarks, and captured complete prioritized breadth baseline
- [x] Phase 5 (`#3` + `#1` + `#2` + `#8`, merged to `master` at `1ab363b1`): NEAR-GAS cliff caps (`60ac3515`), safe-Rust call-by-need bytecode VM (`a8b6ec3e`, `5e93809f`, `83b03d9c`), packed receipts & 2-tier packed segment store (`heather gc`, 4,025 → 28 files) + lazy catalog/flat `InternTable`/`Prefix::occupied`/`CachedCalling` (`23744396`, `9d118338`, `fa78392b`, `4a18fa06`), and arena-native `k1-omega`/`Local` tactics/zero-`k1::Expr` `QuestionPool` `ask.rs` (`d6d3475c`, `947ed8c2`, `4c010ffd`)
- [ ] Wave A: `tactic:ground` non-step loop + `bv_decide` sparse/windowed LRAT + `elab:lift`/`decreases`/`[NEAR-GAS!]` cliffs + `vm.rs` open-term/batched-fuel upgrades
- [ ] Wave B: Shared immutable `World` slab (`GlobalId(ModId, LocalId)`) + zero-copy mmap slab store + sub-30ms warm manifest
- [ ] Wave C: Unified closure-NbE elaborator (`Val::Meta`, de Bruijn levels) retiring `ask.rs` and `bridge.rs::export`
- [ ] Wave D: Reflective Farkas `omega`/`linarith`/`ring` + arena-native `k1-tactics` + native x86-64 compiled closed kernel evaluator
- [ ] Phase 6: Self-hosted verified VM/evaluator in Heather (`lib/k1/vm/`) compiled via `lib/native`

## Resume
Continue Wave A on `perf/100x-wave-a` from the [ground design](../docs/tactics/ground-design.md) and [A1 blueprint](../docs/perf/wave-a1-ground-blueprint.md). The [original traces and remaining blueprints](../docs/perf/README.md) refer to `master` at `1ab363b1`. Use `scripts/perf audit target/library-profile.json` after a cold library check. Compare `scripts/perf why Sound::spent lib/x86/Proofs/Encode/Sound.hthr` with `scripts/perf why Native::Owning::Outline::step_right lib/native/owning/proofs/operations_drawn.hthr`.

Use the focused checks below while iterating. The [full suite](../issues/native-test-build-cost.md) spends most of its time compiling and running programs in CLI tests on this cloud host. Run the suite on its own, and keep the checkout and its cache separate from any comparison build.

```sh
scripts/test --release -p heather-k1-arena
scripts/test --release -p heather-elab-v2-arena --lib --test proof_terms --test tactics --test defer_and_resources
scripts/test --release -p heather-k1-cli --test ground --test bv_decide --test recursion
scripts/test --release -p heather-k1-corpus --test bv_certificates --test growth
```

Build with `cargo build --release -p heather-k1-bench`. Run `MEMORY_GIB=16 CPU_SECONDS=180 scripts/capped target/release/heather-k1-bench --suite scale --only ground/ --table --limit 8000` to reach the largest inputs on both versions. For the combined results use `--suite micro,scale,projects --table --limit 250` instead.

## Handoff
- Compare `Sound::spent` with the 517,889 elaborator steps in `6e09e2e8f`. Check `Address::vsib_sound` for changes in proof size and `Complete::holds_at` for failed rewrites.
- For A2 and A4 compare `Native::Spread::down64` in `lib/native/machine/lanes/together.hthr` and `upper_half` in `single.hthr`. Entering the VM on every open result can duplicate the arguments of a stuck call. Keep the [compiler examples](../issues/native-compiler-overflow-on-block-examples.md) in the comparison.
- For A3 run the `decreases` and `while` scale cases and check for wasted attempts under `scripts/perf why` on `Shelves::wrote` and `place_of_time`.
- Phase 5 merged cleanly to `master` (`1ab363b1`, pushed to `origin/master`), verified with `defer_and_resources` (10/10) and clean cold `scripts/test --library` (`1,877` files / `59,821` decls, 0 errors).
- Active workstream: executing the 4-pillar 100×–1000× roadmap (Waves A → D) on `perf/100x-wave-a`. Detailed line-numbered blueprints for A1, A3, A4/Wave B, A2 starting pointers, and live `scripts/perf why` traces are committed in [docs/perf/README.md](../docs/perf/README.md).
- Keep `crates/k1` untouched as the small offline auditor (`heather replay`), and update [trust-base.md](../docs/trust-base.md) alongside any kernel shortcut or cache-format change.
