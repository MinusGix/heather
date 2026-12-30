---
title: Maintain a unified, apples-to-apples benchmark document for generated code and toolchain speed
reviewed: 2026-12-30
milestone: [nc-optimizer, nc-way-down]
---
## Done when
One canonical benchmark report covers both **how fast Heather's compiled code runs** (against C, Rust, and real tools like `rg`) and **how fast Heather itself checks, edits, builds, and runs code** — using apples-to-apples comparisons, honest medians and spreads, instruction counts, cache-exceeding workloads, and a recorded history that catches regressions across commits instead of silently drifting.

## Evidence
- **Generated-code benchmarks exist** in [`bench/results/README.md`](../bench/results/README.md) (`scripts/race`, 42 programs, last recorded 2026-12-25 at `fe564a19a`) and [`bench/search/README.md`](../bench/search/README.md) (`hgrep` search cores vs `rg` and GNU `grep`).
- **Toolchain benchmarks exist** in [`perf/README.md`](../perf/README.md) (`scripts/perf`, cold/warm/edit checks, `k1-bench` scaling slopes, phase breakdowns), [`perf/2026-12-check-speed.md`](../perf/2026-12-check-speed.md), and [`docs/infrastructure/structural-costs.md`](../docs/infrastructure/structural-costs.md).
- **Known gaps today:**
  - `scripts/race` headline averages (`0.84× gcc -O2`) mix hand-vectorized `Lanes` benchmarks (and four `sum` variants) against scalar `gcc -O2` (which disables auto-vectorization) and take `min` (`took[0]`) of up to 20,000 runs ([audit-2026-12-25.md](../docs/infrastructure/audit-2026-12-25.md#42-cost-proofs--benchmark-methodology-overstatements)).
  - `perf/history.jsonl` has only two entries, both from 2026-12-23, so none of the Dec 24–30 library growth or `perf/iteration-and-checker-speed` wins are tracked on a timeline.
  - Several critical workloads are unmeasured or split across separate docs: `heather build` / `heather run` cold vs incremental latency, LSP edit-to-diagnostic latency, memory-footprint / peak RSS, large out-of-cache inputs, binary/code size, and proof/compilation cost side-by-side with runtime.

## Remaining
- **1. Fix generated-code benchmark methodology (`scripts/race` & `bench/results/`):**
  - Separate headline summaries cleanly into **(a) scalar vs scalar** (`Heather scalar` vs `gcc -O2`, `clang -O2`, `rustc -O`), **(b) vectorized vs vectorized** (`Heather Lanes/auto-vec` vs `gcc -O3 -march=native` / `clang -O3 -march=native`), and **(c) whole-program / real workloads** (`hgrep` vs `rg`, `hlex`, crypto SHA-2/AES, ELF validator, and future parser/scientific/JIT kernels).
  - Report **median and IQR / p95** (instead of `min` `took[0]`), alongside exact instruction counts, code size (`.text` + `.rodata` bytes), and compile/proof kernel steps + wall time.
  - Include L1, L2, and out-of-LLC (>64 MiB) input sizes and keep the 4-alignment placement brackets ([[native-loop-placement]]).
  - List current losses prominently (e.g., `copy_bytes`, `matmul`, `lz4`, `json_scan`, `count_bits` without `popcnt`, `sha256_block`) with root-cause links.
- **2. Expand and unify toolchain speed tracking (`scripts/perf` & `perf/history.jsonl`):**
  - Record fresh baselines in `perf/history.jsonl` after major merges (including the `perf/iteration-and-checker-speed` merge and ongoing checker-speed rounds).
  - Measure and report against the **<1 second interactive budget**:
    - **Checker:** cold & warm `lib/std`, `lib/x86`, `lib/native`, `lib/k1` (wall, CPU, peak RSS, exact instructions/steps); single-file edit latency (comment, leaf theorem, core theorem in `nat`/`list`); replay time (`k1-arena` vs small `k1` vs Lean checker).
    - **Native builds:** `heather build` cold, warm (`.k1b` hit), and single-function edit for small export (1–5 fns), medium standalone (`cat`/`hgrep`), and heap/vector program (`RoomVec` primes); `heather run` startup latency ([[proof-loads-what-it-mentions]], [[compiler-questions-load-the-rules-again]]).
    - **Scaling slopes (`crates/k1-bench`):** track doubling factors for `ground`, `omega`, `bv_decide`, `ring`, `simp`, `rw`, deep `let` chains, large inductives, and typeclass hierarchies so super-linear regressions surface immediately.
    - **Editor / LSP:** open-file and edit-to-diagnostic latency on small and large (`std`/`x86`) files.
- **3. Publish one canonical benchmark document (`docs/benchmarks.md`) and a regression guardrail:**
  - Create `docs/benchmarks.md` (linked from `docs/README.md`) summarizing both halves with hardware/toolchain provenance, exact reproduction commands, current numbers, known regressions/losses, and links to full per-program pages (`bench/results/`, `bench/search/`, `target/perf/index.html`).
  - Add a lightweight instruction/step regression check (deterministic, machine-independent; see [[cloud-benchmarks]]) so CI or `scripts/perf diff` flags >10% step/instruction jumps on `k1-bench` slopes and `std` cold/warm checks.

## Resume
1. Coordinate with the active compiler-speed thread so toolchain measurements capture its baseline and improvements cleanly.
2. Update `scripts/race` to split scalar vs vectorized summaries and compute median/IQR instead of `took[0]`, plus include `clang -O2`/`-O3` if installed and `.text` byte sizes + build steps.
3. Run `scripts/perf --record` on current `master` to bring `perf/history.jsonl` up to date, and add `heather build` (cold / warm / 1-edit) and `heather run` scenarios to `scripts/perf`.
4. Draft `docs/benchmarks.md` combining the generated-code and toolchain tables, link it from `docs/README.md` (verify with `scripts/test -p heather-k1-cli --test front_door links`), and verify with `scripts/race --check` and `scripts/perf --quick`.

## Handoff
- **Generated-code harness:** `scripts/race`, `bench/README.md`, `bench/results/README.md`, `bench/what-would-help.md`, `bench/search/README.md`, `bench/clock/README.md`. Only the race workflow should bulk-regenerate per-program `bench/results/*.md` pages to avoid merge conflicts ([parallel-work.md](../docs/infrastructure/parallel-work.md)).
- **Toolchain harness:** `scripts/perf`, `perf/README.md`, `perf/history.jsonl`, `crates/k1-bench/src/lib.rs`, `crates/trace/`. Follow `CLAUDE.md` §4: describe architectural costs by shape/scaling in design docs, and keep wall-clock tables strictly tied to commit SHA, CPU model, thread count, and exact instruction/step counts.
- **Related workstreams and issues:** `work/native-race.md`, `work/compiler-speed.md`, [[native-loop-placement]], [[optimizer-infers-from-a-processor-model]], [[proof-loads-what-it-mentions]], [[compiler-questions-load-the-rules-again]], [[declarations-restart-for-imports]], [[cloud-benchmarks]].
- **Important guardrails:** Never run uncapped `heather` (`scripts/capped`), build release before capping (`CLAUDE.md` §1), and never use misleading cross-category averages (e.g. SIMD Heather vs scalar `gcc -O2`) in headline numbers.
