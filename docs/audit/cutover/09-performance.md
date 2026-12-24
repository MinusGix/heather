# Area 9: Performance

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 132 / 132 files (`342,093` lines, 0 unread)
- **Opponent pass:** 12 findings challenged (`P-01..P-12`); **0 removed**, **2 reclassified** (`P-04`: A/E → D/E per Minus's Decision 1 on 2026-12-23; `P-10`: A → C because 3 crate-local native runtime benchmarks exist on master), **10 confirmed** (and 2 additional `together.rs` skip shapes discovered on `P-07`).

---

## Findings

### P-01 — No declaration-level incremental cache, intra-module edit replay, or cross-module verdict store
- **Class:** A (plus early design notes on `origin/claude/editor` `431efaa7c`, `docs/infrastructure/editor-design.md:1-35`: *"Nothing here is built, measured or decided"*)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/src/decl_cache.rs` (2,986L) + `decl_cache/{edit_runs,exact_edit,identity,module_records,retained}.rs` + `crates/elab/src/module_pass/opaque.rs` (`ProofPrefix::recheck_opaque`) replayed individual declarations inside an edited module (`mod-*.hscc`, `HTHEDT\0\x02`), and `crates/cache/src/{lib,merkle,store}.rs` cached Merkle-hashed kernel verdicts across modules.
- **What happens today:** `crates/k1-modules/src/{receipt.rs:62-97,storage.rs:475-479,lazy.rs:582-596}` caches strictly at **module granularity** (`.k1t` receipts + `.k1s` K1DB segments + `.k1r` registry sidecars). Proof edits stop downstream invalidation cleanly, and `lazy.rs` lazily hydrates *imported* slots, but the edited module itself is always re-elaborated and re-checked from declaration 0.
  - Searches: (1) `git grep -nE 'DeclRecordCache|IncrementalDeclProvider|DemandDeclProvider' -- crates scripts perf` → 0 hits; (2) `git grep -nE 'ItemSlice|recheck_opaque|ProofPrefix|ResidentProof' -- crates scripts perf` → 0 hits; (3) `git grep -nE 'replay_decl|HTHEDT' -- crates scripts perf` → 0 in `crates/`.
- **Who used it:** Large multi-theorem files (`lib/x86/`, `lib/std/data/`), editor/daemon edit loop.
- **Why it matters:** Editing one theorem proof near the bottom of a large file re-checks every earlier declaration in that file.
- **How to get it back:** Keep in-memory `Module::copy` declaration checkpoints for editor/watch sessions (medium, sketched on `origin/claude/editor`).
- **How sure:** Certain.

### P-02 — No `--only` single-declaration checking / demand-cone targeting
- **Class:** A (no drop decision)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/elab/src/module_pass.rs:26-36` (`DemandTargets::Items`), `module_delta.rs:117-146` (`SlicePlan::force`), and `heather check --only <decl>` checked a single declaration against cached dependencies.
- **What happens today:** `crates/k1-cli/src/lib.rs:95-96` accepts only file/directory paths. `--watch NAME` (`check.rs:51-59`, `trace/src/watch.rs:57-75`) forces full-module cache bypass and checks the entire file to trace `NAME`.
  - Searches: (1) `git grep -nE '--only' -- crates scripts perf` → 0 in `k1-cli`/`k1-modules`; (2) `git grep -nE 'skip_names|DemandTargets|check_module_delta_only' -- crates scripts perf` → 0 hits; (3) direct read of `k1-cli/src/lib.rs:95-96` and `project.rs:248-281`.
- **Who used it:** Performance debugging and iterating on one slow theorem inside a large module.
- **Why it matters:** Cannot isolate one slow declaration in a large file without paying for the rest of the file.
- **How to get it back:** Add `--only <decl>` stopping elaboration after the named declaration (size: small–medium).
- **How sure:** Certain.

### P-03 — Manual cache-invalidation `KEY` instead of automatic `build.rs` source fingerprinting; no multi-kernel sections or `AcceptStale`
- **Class:** C (partly there, more fragile)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/build.rs:29-59` automatically SHA-256-hashed `crates/{kernel,syntax,elab}/src` into `HEATHER_KERNEL_SEMANTICS` / `HEATHER_ELABORATOR_SEMANTICS`; `store.rs:57-73` kept up to `MAX_KERNELS = 4` sections for 7 days; `module_image.rs:84-103` offered `ImageFreshness::AcceptStale`.
- **What happens today:** `crates/k1-modules/src/lib.rs:869` uses a manual string constant `const KEY: &[u8] = b"K1DB/modules10/elab57";` (`CLAUDE.md:94-97` warns agents to bump it manually; `crates/k1-modules/README.md:149` is already drifted at `elab53`). No K1 crate has a Cargo `build.rs` source fingerprint. `.k1t` receipts overwrite per module name (though content-addressed `.k1s` files at `storage.rs:479` coexist across `KEY`s), and there is no `AcceptStale`.
  - Searches: (1) `git grep -nE 'HEATHER_KERNEL_SEMANTICS|SemanticsIdentity' -- crates scripts perf` → 0 hits; (2) `find crates -name build.rs` → only `crates/sat/build.rs`; (3) direct read of `k1-modules/src/lib.rs:869` and `receipt.rs:34,62-65`.
- **Who used it:** Every developer switching branches or editing `elab-v2-arena`/`k1-arena` with a warm `--cache`.
- **Why it matters:** Forgetting to bump `KEY` causes silent false cache hits and stale receipts hiding regressions.
- **How to get it back:** Port a small `build.rs` hashing `crates/{syntax-v2,elab-v2-arena,k1,k1-arena,k1-modules,k1-tactics,k1-omega,k1-derive}/src` into `k1-modules` (size: small, ~60 LOC).
- **How sure:** Certain.

### P-04 — Shared `~/.cache/heather`, standalone default cache, and warmed release cache dropped on purpose (Class D), leaving broken release scripts (Class A/E)
- **Class:** D (opponent pass reclassified A → D per Minus's settled Decision 1 on 2026-12-23: `docs/infrastructure/projects-and-packaging-design.md:49-53,254,263-277`: *"A shared cache for all projects, a warmed cache in the release, cache status, cache prune | **Not needed now.** They existed because a first check took minutes. It takes about a second. See decision 1 ... **1 to 3 are decided: Minus agreed to them as built on 2026-12-23.**"*) + stale scripts (`scripts/package-release:44,61-65`, `scripts/warm-release-cache:40,56-86` still invoke deleted `heather-cli` and `--cache-dir`)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/src/lib.rs:57-174` resolved `$HEATHER_CACHE_DIR` / `$XDG_CACHE_HOME/heather` / `~/.cache/heather` and a read-only shipped `<exe>/../share/heather/cache`.
- **What happens today:** Projects cache in `<project>/target/cache`; standalone files without `--cache` use a temporary directory deleted on exit (`k1-cli/src/lib.rs:28-39`).
  - Searches: (1) `git grep -nE 'READONLY_DIR|readonly_dir|fallback_dir' -- crates scripts perf` → 0 hits; (2) `git grep -nE 'share/heather/cache' -- crates scripts perf` → only broken `scripts/{package-release,warm-release-cache}`; (3) `git grep -nE 'HEATHER_CACHE_DIR' -- crates/` → 0 hits.
- **Who used it:** Standalone `heather check` invocations and release tarballs.
- **Why it matters:** Intentionally dropped for now while cold `std` is fast (~3s), though `scripts/package-release` and `scripts/warm-release-cache` need cleanup.
- **How to get it back:** Leave dropped per Decision 1; update `scripts/package-release` and retire `scripts/warm-release-cache` (size: small).
- **How sure:** Certain.

### P-05 — `heather gc` prunes only orphan `.k1r` registry sidecars — no `.k1s`/`.k1t` pruning or automatic disk-budget sweep
- **Class:** C (partly there, weaker)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/src/module_image.rs:502-680` enforced an automatic 4 GiB disk budget (`DEFAULT_RETAIN_BYTES`, throttled every 120s), and `store.rs:64-103` auto-compacted journals and evicted old sections.
- **What happens today:** `crates/k1-cli/src/gc.rs:36-58` and `crates/k1-modules/src/storage.rs:966-1007` (`prune_registry_sidecars`) only delete unreferenced `.k1r` sidecars offline; content-addressed `.k1s` segments (`storage.rs:479`, one per edit) and `.k1t` receipts grow without bound.
  - Searches: (1) `git grep -nE 'DEFAULT_RETAIN_BYTES|retain_bytes|MAX_KERNELS' -- crates scripts perf` → 0 hits; (2) `git grep -nE 'remove_file.*k1s|prune.*segment|prune.*receipt' -- crates scripts perf` → 0 hits; (3) direct read of `gc.rs:36-58` and `storage.rs:966-1007`.
- **Who used it:** Every long-lived `--cache` / `target/cache` directory.
- **Why it matters:** Active checkouts accumulate gigabytes of dead `.k1s` segments across edits and `KEY` bumps with no `gc` cleanup.
- **How to get it back:** Extend `heather gc` to keep only `.k1s` segments referenced by live `.k1t` receipts (size: small).
- **How sure:** Certain.

### P-06 — No intra-file demand-driven elaboration or cyclic multi-file SCC checking
- **Class:** C (lazy import hydration works well in `k1-modules/src/lazy.rs`; intra-file forward references and cyclic file imports are absent — cycles are planned in `docs/infrastructure/projects-and-packaging-design.md:315-319`)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/elab/src/{demand.rs,demand_index.rs,module_pass.rs}` supported static AST head indexing, intra-file forward references, partial demand cones, and cyclic multi-file SCC elaboration (`elab_cyclic_modules_cached`).
- **What happens today:** `crates/k1-modules/src/files.rs:325-338` (`line 336`) and `lib.rs:1211-1212` reject import cycles; `lib.rs:731-754` and `elab-v2-arena/src/lib.rs:438-478` elaborate strictly top-to-bottom.
  - Searches: (1) `git grep -nE 'DemandIndex|elab_modules_on_demand|elab_cyclic_modules' -- crates/` → 0 hits; (2) direct read of `files.rs:325-338` and `lib.rs:731-754,1211-1212`.
- **Who used it:** Cyclic module graphs and order-independent files.
- **Why it matters:** Cross-file mutual recursion is rejected; within a file, definitions must appear in strict dependency order (except explicit `mutual` inductives).
- **How to get it back:** Port cyclic SCC loading per `projects-and-packaging-design.md:315-319` if needed (size: medium–large).
- **How sure:** Certain.

### P-07 — Parallel checking has no worker-count control and skips `together.rs` intra-module theorem parallelism on 6 common module shapes
- **Class:** C (partly there: parallel module graph + `together.rs` work-stealing exist and are fast, with concrete gaps)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/elab/src/{pool.rs:536-573,parallel_theorems.rs:246}` honored `--kernel-workers`, `HEATHER_KERNEL_WORKERS`, `--theorem-workers`, `HEATHER_THEOREM_WORKERS`, and `HEATHER_MODULE_WORKERS`, and ran parallel leaf theorems on any module.
- **What happens today:**
  - `crates/k1-modules/src/schedule.rs:14` hardcodes `thread::available_parallelism().map_or(2, usize::from).clamp(2, 16)` with zero CLI flag or env var to control thread count (even under `taskset -c 2` in `scripts/perf:237`, `.clamp(2, 16)` still spawns 2 threads!).
  - `together::run` is invoked ONLY inside `lazy::Index::compile` (`lazy.rs:240`), so `build_one` (`lib.rs:1109-1118`) and `lazy.rs:235-237` skip intra-module theorem parallelism whenever: (1) 0 imports (`slots.is_empty()`), (2) sole-parent arena transfer (`prefix.is_some()`), (3) any `derive`/`generate` (`!unit.derives.is_empty()`), (4) `grind` or registered tactics, (5) built-in tactics before any import has installed phase-2 `#omega/*` helpers (`lazy.rs:237`), or (6) fallback to `compile_full`.
  - Searches: (1) `git grep -nE 'HEATHER_KERNEL_WORKERS|HEATHER_THEOREM_WORKERS|HEATHER_MODULE_WORKERS' -- crates/` → 0 hits; (2) `git grep -nE 'available_parallelism|--jobs' -- crates/` → only `schedule.rs:14` in `k1-modules` (`--jobs` only in K0 `core-kernel`); (3) direct read of `lib.rs:1104-1118` and `lazy.rs:235-240`.
- **Who used it:** Single-core benchmarking, memory-constrained hosts, standalone large proof files.
- **Why it matters:** Users cannot pass `--jobs 1` for deterministic single-core runs or cap RAM under `scripts/capped`, and standalone/root/sole-parent proof files never get multi-core theorem proving.
- **How to get it back:** Add `--jobs` / `HEATHER_JOBS` to `schedule.rs:14` (small, ~15 LOC) and enable `together.rs` on `compile_full` / 0-import / sole-parent modules (small–medium).
- **How sure:** Certain.

### P-08 — No persistent daemon / warm-cache resident server
- **Class:** A (plus design notes on `origin/claude/editor` `431efaa7c`, `docs/infrastructure/editor-design.md:10-12,54-59`; `projects-and-packaging-design.md:246,260` defers `daemon`, not dropped)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/src/lib.rs:219-231,376-408` + `decl_cache/retained.rs` kept worlds and proof checkpoints warm in RAM across CLI/LSP invocations.
- **What happens today:** `crates/k1-cli/src/watch.rs:38` spawns a fresh `heather check` subprocess per edit. `Build::with_client` / `Client::check` (`lazy.rs:514,582`, achieving 27.6 µs per edit on `std::std`) is only called in examples and tests, never wired to `k1-cli`.
  - Searches: (1) `git grep -nE 'ResidentProof|refresh_journal|Shared::worlds' -- crates/` → 0 hits; (2) `git grep -nE 'with_client' -- crates/` → only `lazy.rs`, `examples/hydration.rs`, `tests/project.rs`.
- **Who used it:** Interactive edit-check loop (`heather watch`, `heather daemon`, `heather-lsp`).
- **Why it matters:** Even though K1 already built the fast 28 µs `Client::check` engine, `heather watch` does not use it yet.
- **How to get it back:** Wire `Build::with_client` / `Client::check` into `heather watch` and future `heather lsp` (size: small–medium).
- **How sure:** Certain.

### P-09 — Profiling & timings lack per-scope peak RSS growth, crash-safe live streaming (`.open.tsv`), and ambient test timings (`HEATHER_TIMINGS_DIR`)
- **Class:** C (partly there: `crates/trace` + `scripts/perf why/ab/diff/functions` are cleaner and stronger on CPU/step drill-down, but lack memory/crash-safety features)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/elab/src/stats.rs` (1,267L) recorded per-scope `VmHWM` `peak_growth_kb` (`stats.rs:582-589`), streamed every closed scope unbuffered to disk + `<stem>.open.tsv` / `stats::running()` so killed runs still named the culprit (`stats.rs:689-705,957-1037`), and supported `HEATHER_TIMINGS_DIR`.
- **What happens today:** `crates/trace/src/{lib.rs:23-51,watch.rs:24-52}` records timestamps and step counts only (zero per-scope memory/RSS), buffers all jobs in memory until `check()` returns (`k1-cli/src/check.rs:14-27` — so OOM/timeout kills under `scripts/capped` emit zero profile/timings output!), and `HEATHER_TIMINGS_DIR` has zero readers in `crates/` (leftover in `scripts/run-test-targets.mjs:345,1315`).
  - Searches: (1) `git grep -nE 'peak_growth_kb|VmHWM' -- crates/trace crates/k1-cli` → 0 hits; (2) `git grep -nE 'live_table|open\.tsv|stats::running' -- crates/` → 0 hits; (3) direct read of `crates/trace/src/lib.rs:18-70` and `k1-cli/src/check.rs:14-27`.
- **Who used it:** Diagnosing OOMs and hangs under memory/time caps.
- **Why it matters:** When a proof hits the 8 GiB / 120s `scripts/capped` rail, `--timings` and `--profile` produce nothing at all.
- **How to get it back:** Stream JSONL/TSV progress lines on declaration completion and sample `VmHWM` per module/decl in `crates/trace` (size: small).
- **How sure:** Certain.

### P-10 — Native emitted-code runtime speed benchmarks are un-gated crate examples (no integrated suite or `pack`/`regex`/direct-x86 coverage)
- **Class:** C (opponent pass reclassified A → C: 3 real native runtime benchmarks DO exist on master — `crates/k1-owned/examples/bench.rs` + `driver.c`, `crates/k1-codegen/examples/decreases_bench.rs`, and `crates/k1-codegen/tests/support/benchmark.rs` — but none is gated against a baseline, integrated into `scripts/perf`, or covers `lib/native`/`pack`/`regex`)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/linked/benches/native/**` + `baseline.tsv` (4,673L, callgrind instruction classes, `scripts/bench-native --check`) and `perf/bench/{kernels,pack,regex}/**` (33 files vs C/zlib/libdeflate/RE2/rebar).
- **What happens today:** Three manual/ignored crate benchmarks exist (`k1-owned/examples/bench.rs`, `k1-codegen/examples/decreases_bench.rs`, `k1-codegen/tests/support/benchmark.rs`), while `scripts/perf` benchmarks compiler/kernel speed only and has no `lib/native` emitted-code speed runner.
  - Searches: (1) `git grep -nE 'bench-native|callgrind|rebar' -- crates scripts perf` → 0 hits; (2) direct inspection of `crates/k1-owned/examples/bench.rs`, `crates/k1-codegen/examples/decreases_bench.rs`, `crates/k1-codegen/tests/support/benchmark.rs`.
- **Who used it:** Tracking emitted native code speed against GCC `-O2` and Rust.
- **Why it matters:** As `lib/native`'s optimizer is built (Part C of `compiler-design.md`), an automated `scripts/perf` native speed check will be needed.
- **How to get it back:** Add a `lib/native` benchmark subcommand to `scripts/perf` once Part D object emission lands (size: medium).
- **How sure:** Certain.

### P-11 — Benchmark gating lost stack-depth bisection (`stack.rs`), `cargo bench` targets, and deterministic multi-stage cache/edit count gates (`scripts/bench-modules`)
- **Class:** C (partly there: `crates/k1-bench` + `crates/k1-corpus/tests/growth.rs` + `growth.tsv` provide a strong deterministic step/byte scaling gate across 32 cases, while stack-depth and cache-edit gates are gone)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/kernel/benches/kernel/stack.rs` (255L) bisected exact stack bytes/frame; `scripts/bench-modules` gated 20 edit/shift/undo/redo stages on deterministic cache/decode/publish counts; 3 crates had `cargo bench` targets.
- **What happens today:** Zero `[[bench]]` targets and zero stack-depth bisection exist; `crates/k1-bench/src/main.rs:146-195` (`PROJECTS` cold/warm/leaf-edit/root-edit) is wall-clock only and ungated in `growth.rs` (which gates only the 32 single-file `CASES`).
  - Searches: (1) `git grep -nE 'bisect.*stack|bytes.*frame|stack depth' -- crates scripts perf` → 0 hits; (2) `git grep -nE '\[\[bench\]\]' Cargo.toml crates/*/Cargo.toml` → 0 hits; (3) direct read of `k1-bench/src/main.rs:146-195` and `k1-corpus/tests/growth.rs`.
- **Who used it:** Catching stack frame blowups and incremental cache regressions in `scripts/test`.
- **Why it matters:** Cache hydration regressions (extra restarts or broken early cutoff) can slip in without failing `growth.rs`.
- **How to get it back:** Add deterministic cache-hit/hydration/restart assertions on `PROJECTS` inside `k1-modules` tests (size: small).
- **How sure:** Certain.

### P-12 — `unsafe` x86 SHA-NI intrinsics and legacy perf snapshots/fixtures dropped on purpose
- **Class:** D (`Cargo.toml:27-28` `unsafe_code = "forbid"`; `docs/kernel/k1-vs-legacy-perf-record.md:7`; `crates/elab-v2-arena/src/sha.rs:1` *"Portable SHA-256 from crates/cache/src/sha256.rs, scalar path only"*; `perf/README.md:98-99` *"The measurements and tools of the previous toolchain are in the tag `legacy-final-2026-12`"*)
- **Area:** 9 (Performance)
- **What you could do before:** `crates/cache/src/sha256.rs:176-331` x86 SHA-NI (`unsafe`) + 17 `perf/snapshots/*.json` (286k lines) + 13 `perf/fixtures/**`.
- **What happens today:** Zero-`unsafe` portable scalar SHA-256 + `perf/history.jsonl` + `docs/kernel/k1-vs-legacy-perf-record.md`.
- **How to get it back:** Leave dropped per policy.
- **How sure:** Certain.

---

## Verified Present / Improved on `origin/master`

- **Order-of-magnitude baseline speedups (`docs/kernel/k1-vs-legacy-perf-record.md`, `perf/history.jsonl`):** `k1-arena` 8.14M decls/s @ 100k (59 ns rewind); `lib/std` 3.42 s cold / 38 ms warm / 55 ms comment edit; `lib/c0` 1.75 s cold / 23 ms warm; cache/module Rust LOC cut 4.7× with zero `unsafe`.
- **Module-level `.k1t` receipts with early cutoff (`receipt.rs`):** warm checks open neither source ASTs nor `.k1s` segments.
- **Zero-copy `K1DB` (`k1-store`) + lazy import hydration (`lazy.rs`) + `Client::check` (`27.6 µs` on `std::std`).**
- **Critical-path parallel module scheduler (`schedule.rs`) + dynamic work-stealing theorem proving (`together.rs`) + parallel small-kernel proof replay (`reference.rs`).**
- **Drill-down profiler (`crates/trace`, `scripts/perf why/ab/diff/functions`, `scripts/perf.html`) + deterministic `growth.rs` scaling gate.**
- **Active speed branch:** `origin/claude/check-speed` (`8d3d3284f`, incremental speedups in `tactics/ground` and `k1-omega`).
