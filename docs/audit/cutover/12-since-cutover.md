# Area 12: Since the Cutover (`legacy-final-2026-12..origin/master`)

- **Before (`legacy-final-2026-12`):** `c2f4c5bd9c2843968b07a53b431d6c911b559959`
- **Cutover commit:** `749bda19a0fc87d941f8ab99521d950ebf3d0b01` (2026-12-21)
- **After (audit baseline):** `39bdada8724676dc062f6c8f508e2fd1701de959` (`502` commits after `749bda19a`; notes included where subsequent `origin/master` commits `4f56c441b`–`83527a918` settled or cleaned up items)
- **Opponent pass:** 10 findings challenged (`S-01..S-10`); **1 removed/disproved** (`S-07` `counting.hthr` was created post-cutover and replaced in the same commit stack), **3 reclassified** (`S-01`: F+A/C → F+D per Minus's 2026-12-23 decision in `docs/language/division-design.md`; `S-02`: F+C → F+D+C narrowed to 4 `ordered_field` lemmas; `S-08`: C → D per `0ff1ebce7`), **6 confirmed** (with major factual corrections on `S-03`).

---

## Prompt Lead Resolved: `crates/k1-corpus` (`360 → 276` files) — **Zero Lost Files**

Every file in `crates/k1-corpus` is 100% accounted for:
- At `legacy-final-2026-12` (`c2f4c5bd9`): **360** files.
- Cutover commit `749bda19a`: **all 95 files** under `crates/k1-corpus/full/{c0,core,data,num,tactic,tactic_engines}/` were cleanly promoted into top-level `lib/` (`88` byte-identical blobs, `6` READMEs updated, `common.hthr` updated to `export import`) and `1` helper (`tests/support/library.rs`) was added → `360 - 95 + 1 = 266`.
- Post-cutover (`749bda19a..39bdada87`): **10 net new test/data files** added (`bv_certificates.rs`, `damage.rs`, `ergonomics_and_tactics.rs`, `growth.rs`, `growth.tsv`, `k1_in_k1.rs`, `native_dyadic.rs`, `std_algebra_tactics.rs`, `support/scopes.rs`, `trait_bounds_and_syntax.rs`) → **`276` files**. (Nine post-cutover `std_*.rs` files were consolidated into `crates/k1-cli/tests/library.rs` in `8f75392ba`; see `S-03`.)

---

## Findings (9 Confirmed after Opponent Pass; `S-07` Removed)

### S-01 — `lib/std/algebra/field_division.hthr` (`OrderedField::div` + 37 laws) deleted; notation/positivity in flight (`F`), hand-stated `div` laws dropped on purpose (`D`)
- **Class:** F (`origin/claude/design-division` `3ab0e1a79` restores `inv as ⁻¹`, `/`, `inv_neg`, `inv_apart`, `inv_congr`, and `sign`/`positivity`) + D (opponent pass proved Minus explicitly decided on 2026-12-23 to replace `OrderedField::div` and hand-stated division lemmas with `a * b⁻¹` + `by ring` / `by positivity`: `docs/language/division-design.md:74-76,313,433-441` — *"1. `x / y` is `x * y⁻¹`... `x / y` has no field, no definition and no lemmas. A lemma such as `(a + b) / c ≈ a / c + b / c` is `by ring`"*).
- **Area:** 12 (Since the cutover)
- **What you could do before:** `lib/std/algebra/field_division.hthr` (134 lines, before commit `961bf80df` on 2026-12-23) defined `Invertible`, `OrderedField::inv`, `OrderedField::div`, and 37 algebraic division/inverse laws (`div_mul_cancel`, `add_div`, `inv_inv`, `positive_div`, etc.).
- **What happens today (at `39bdada87`):** Deleted in `961bf80df` ("Remove RingOps and RingLaws") before `design-division` landed, leaving `lib/std/algebra/field.hthr` (54 lines) with only `inv`, `mul_inv`, `half`, and 7 lemmas — so on `39bdada87` there is neither `div` nor `/` notation nor `ring` inverse support yet.
  - Searches: (1) `git grep -nE 'field_division|OrderedField::div|div_mul_cancel' 39bdada87 -- lib/std/algebra/` → 0 hits; (2) `git grep -nE 'theorem inv_inv|theorem add_div' 39bdada87 -- lib/std/algebra/` → 0 hits; (3) verified `origin/claude/design-division` and `docs/language/division-design.md:74-76,313,433-441`.
- **Who used it:** Algebra and analysis proofs dividing by field elements.
- **Why it matters:** Deleting `field_division.hthr` before landing `design-division` created a temporary gap on `master` until `x / y`, `ring` inverses, and `positivity` merge.
- **How to get it back:** Land `origin/claude/design-division` (size: small, already written).
- **How sure:** Certain.

### S-02 — `lib/std/algebra/ordered_sign.hthr` replaced/in-flight (`F` + `D`), while 4 named `ordered_field.hthr` lemmas remain missing (`C`)
- **Class:** F (8 remaining sign lemmas restored on `origin/claude/design-division:lib/std/algebra/ordered_ring.hthr`) + D (`PositiveBy`/`NegativeBy`/`NonNegBy`/`ApartBy` wrappers dropped by Minus on 2026-12-23 in `docs/language/division-design.md:315,444`) + C (4 named `ordered_field.hthr` lemmas still absent on both `master` and `design-division`)
- **Area:** 12 (Since the cutover)
- **What you could do before:** Before `961bf80df` (2026-12-23), `ordered_sign.hthr` (16 theorems) and `ordered_field.hthr` (743 lines) included `apart_cotrans`, `mul_le_mono_{l,r}_nonpos`, `mul_cancel_apart_{l,r}`, and `recip_lt_recip`.
- **What happens today:** 7 of `ordered_sign`'s theorems already live in `lib/std/algebra/ordered_ring.hthr`, 8 more are on `origin/claude/design-division`, and `PositiveBy`/`ApartBy` wrappers were intentionally dropped (`division-design.md:315,444`). Only the 4 lemmas `apart_cotrans`, `mul_le_mono_{l,r}_nonpos`, `mul_cancel_apart_{l,r}` (on general `OrderedRing`), and `recip_lt_recip` remain absent everywhere.
  - Searches: (1) `git grep -nE 'apart_cotrans|mul_le_mono_l_nonpos|mul_cancel_apart|recip_lt_recip' 39bdada87 -- lib/std/algebra/` → 0 hits; (2) verified same 4 absent on `origin/claude/design-division`.
- **Who used it:** Ordered ring/field inequality proofs.
- **Why it matters:** Small gap once `design-division` lands; those 4 lemmas are easy to restore if needed.
- **How to get it back:** Land `origin/claude/design-division` and add the 4 missing lemmas to `ordered_ring.hthr`/`field.hthr` (size: small).
- **How sure:** Certain.

### S-03 — Small-kernel (`k1`) replay gate for non-math `lib/std` cut fuel 20× and replaced a named allowlist with an unnamed `<= 187` ceiling
- **Class:** C (partly there: opponent pass confirmed `library.rs:51-72` DID preserve 100% of the named `RESULTS` lists from `std_{analysis_float,category,data_tier2}.rs` and actually improved coverage via `--partial` over legacy tests that aborted on the first slow decl, while genuinely weakening fuel and allowlist precision on non-math `std`)
- **Area:** 12 (Since the cutover)
- **What you could do before:** Before `8f75392ba` (2026-12-23, deleting 9 `crates/k1-corpus/tests/std_*.rs` files), `std_bitvec_crypto.rs`, `std_machine_linux.rs`, and `std_arch_os.rs` replayed at `100_000_000` fuel (`Limits::default().fuel`) and checked exact `(files, decls, theorems)` counts plus a `Kind::CoInd` check on `CoITree` (`std_algebra_itree.rs:99-100`), though hitting any of 4 slow decls aborted replay for the rest of that package.
- **What happens today:** `crates/k1-cli/tests/library.rs:86-107` keeps `ALL_STEPS = 100_000_000`, `slow = 0` on `MATHEMATICS` (9 roots), `std/category`, and `k1`, and uses `--partial` so it checks the rest of `std`. However, `the_rest_of_std_in_the_small_kernel` (`library.rs:99-107`) cuts fuel 20× to `5_000_000` (admitting *"Some of these would finish with more"*) and accepts any `unfinished.len() <= 187` without naming which declarations are permitted to stay unfinished (and dropped the `Kind::CoInd` check on `CoITree`).
  - Searches: (1) `git grep -nE 'std_algebra_itree|std_bitvec_crypto|std_arch_os' 39bdada87 -- crates/` → 0 hits; (2) direct read of `crates/k1-cli/tests/library.rs:46-109`.
- **Who used it:** Workspace CI gate (`scripts/test`).
- **Why it matters:** An unnamed `<= 187` cap allows newly broken or slow proofs in `std` to hide inside the budget if any other proof speeds up.
- **How to get it back:** Pin the exact set of unfinished declaration names (or raise the fuel back toward `100M` as `k1` replay improves) in `crates/k1-cli/tests/library.rs` (size: small).
- **How sure:** Certain.

### S-04 — K1's own cutover scaling records (`SCALE_REPORT.md`, `SCALE_RESULTS.md`) deleted despite cutover plan's preservation rule
- **Class:** A (contradicts `docs/kernel/k1-cutover-plan.md:5`: *"Preserve a clean before/after performance & verification record (already captured in `crates/k1-bench/SCALE_REPORT.md`, `crates/k1-arena/SCALE_RESULTS.md`, and `docs/research-tree-map.md`)"*)
- **Area:** 12 (Since the cutover)
- **What you could do before:** `crates/k1-bench/SCALE_REPORT.md` (264L) and `crates/k1-arena/SCALE_RESULTS.md` (71L) lived on master (and are preserved byte-identical in `legacy-final-2026-12`).
- **What happens today:** Deleted in commit `1d93ee12f` (2026-12-23, "One way to measure: scripts/perf") without mention in the commit message, leaving broken links in `docs/kernel/k1-cutover-plan.md:5`, `docs/kernel/k1-vs-legacy-perf-record.md:64,104`, and `docs/research-tree-map.md:384`.
  - Searches: (1) `git grep -nE 'SCALE_REPORT|SCALE_RESULTS' 39bdada87` → 7 dangling doc links, 0 files.
- **Who used it:** Readers of `k1-cutover-plan.md` and `k1-vs-legacy-perf-record.md`.
- **Why it matters:** Permanent before/after benchmark records referenced from settled cutover docs disappeared from `master`.
- **How to get it back:** Restore both files under `docs/archive/` or `docs/kernel/` and fix the 3 links (size: small).
- **How sure:** Certain.

### S-05 — K1's 74-curve `--scale-suite`, `--scale-audit`, kernel/eval/mathlib/replay harnesses, and 3 infrastructure docs deleted
- **Class:** C (replaced by smaller 33-case parametric slope harness in `crates/k1-bench/src/lib.rs` + `scripts/perf` + `growth.rs`)
- **Area:** 12 (Since the cutover)
- **What you could do before:** Before `1d93ee12f` (2026-12-23), `crates/k1-bench/src/{eval,frontend,kernel,mathlib,scale,scale/*,scale_audit,unified}.rs` (10 files, 2,676 lines, 7 `#[test]`s) ran standalone 10k–100k kernel/eval/mathlib/replay benchmarks and 74-curve `--scale-suite` / `--scale-audit`, alongside `docs/infrastructure/{benchmarking,cloud-benchmarks,frontend-benchmarking}.md` (1,142 lines).
- **What happens today:** Deleted in `1d93ee12f`, leaving broken doc links in `docs/infrastructure/{cache-v1-design,instrumentation-design}.md`, `docs/native/native-benchmarking.md`, and `docs/kernel/k1-audit-gl-gm-gn.md:44`.
  - Searches: `git ls-tree -r --name-only 39bdada87 crates/k1-bench` → only 6 files (`Cargo.toml`, `README.md`, `examples/print.rs`, `src/{lib,library,main}.rs`).
- **Who used it:** K1 scaling audits (`docs/kernel/k1-audit-gl-gm-gn.md`).
- **Why it matters:** Standalone 100k-decl kernel/arena microbenchmarks and cloud benchmarking methodology are gone from `master`.
- **How to get it back:** Keep `scripts/perf` as primary; restore cloud methodology doc to `docs/archive/` or update dangling references (size: small).
- **How sure:** Certain.

### S-06 — Legacy perf scripts & native benchmark harnesses deleted in `1d93ee12f`
- **Class:** D (legacy scripts retired in `1d93ee12f` pointing to `legacy-final-2026-12`) + C (no `scripts/perf` native emitted-code runtime speed harness yet; only crate-local `k1-owned/examples/bench.rs` and `k1-codegen/examples/decreases_bench.rs` remain, while active docs `docs/native/{native-benchmarking,regex-benchmarks,git-packs}.md` still point to deleted `scripts/bench-*`)
- **Area:** 12 (Since the cutover)
- **What you could do before:** 85 files across `scripts/{bench*,timings,perf-web.html,probe-whnf-sharing}` and `perf/{CLAUDE.md,bench/**,fixtures/**,snapshots/**}` (299,877 lines).
- **What happens today:** Replaced for compiler speed by `scripts/perf` + `scripts/perf.html` + `perf/history.jsonl`.
- **Who used it:** Compiler & native speed benchmarking.
- **Why it matters:** Cross-ref P-10; active native docs still instruct running deleted scripts.
- **How to get it back:** Archive/update stale native benchmark docs (small); add `lib/native` speed benchmark to `scripts/perf` when Part D object emission lands (medium).
- **How sure:** Certain.

### S-08 — `scripts/test` collapsed from 638 to 100 lines in cutover commit `749bda19a` (single-lane policy later ratified as Class D)
- **Class:** D (opponent pass reclassified C → D: collapsed in cutover commit `749bda19a`, then explicitly ratified post-baseline in `0ff1ebce7`: *"scripts/test loses --fast, --pr and --long, which all did the same"* and `CLAUDE.md:83-90`: *"One full lane: plain scripts/test runs everything"*)
- **Area:** 12 (Since the cutover)
- **What you could do before:** `scripts/test` (638 lines) had distinct `--fast`, `--pr` (`scripts/affected-targets.mjs`), and `--long` lanes.
- **What happens today:** `scripts/test` (100 lines at `39bdada87`) runs one full lane using `scripts/run-test-binaries`; unused `scripts/{affected-targets.mjs,affected-targets.test.mjs,run-test-targets.mjs}` remain orphaned in `scripts/`.
- **Why it matters:** Intentional single-lane testing policy; only the unused `.mjs` scripts need cleanup.
- **How to get it back:** Leave single-lane policy per `0ff1ebce7`; delete orphaned `.mjs` runner scripts (small).
- **How sure:** Certain.

### S-09 — 6 test files deleted from `crates/core-kernel/tests/` in cutover commit `749bda19a`
- **Class:** D (`docs/kernel/k1-cutover-plan.md:54-56`: *"The 15 retired crates and five legacy bridge sweeps are archived."*)
- **Area:** 12 (Since the cutover)
- **What you could do before:** 5 legacy `export_k0` sweeps + `support/mod.rs` (684 lines) in `crates/core-kernel/tests/`.
- **What happens today:** `crates/core-kernel/tests/` is empty while `crates/core-kernel/src/` (K0) and `crates/k1-k0-check` (43 tests) remain intact.
- **How to get it back:** Leave retired per `k1-cutover-plan.md:55`.
- **How sure:** Certain.

### S-10 — `.heather/config.toml` deleted 1 commit past `39bdada87` (`4f56c441b`)
- **Class:** D (`CLAUDE.md:53-55` at `39bdada87`: *"The K1 CLI has no `--limits` option and does not read `.heather/config.toml` or `HEATHER_LIMITS`"*; deleted in `4f56c441b` because *"nothing reads it"*)
- **Area:** 12 (Since the cutover)
- **How to get it back:** Leave deleted unless workspace config (C-02) is rebuilt.
- **How sure:** Certain.

---

## Verified Harmless Post-Cutover Moves & Cleanups (No Loss)

- **`crates/k1-corpus/full/**` (95 files, `749bda19a`):** Clean promotion into `lib/`.
- **`7d431d18f` (`lib/std` domain-subfolder reorg, 13 D / 293 R):** 100% of declarations in the 4 non-empty deleted files survived in `std/data/tier2.hthr`, `std/text.hthr`, and `std/tactic/core/support.hthr`; `egraph.hthr` moved to `egraph/core.hthr`.
- **`961bf80df` (`RingOps`/`RingLaws` removal outside S-01/S-02):** All headline calculus, analysis, Hurwitz, Taylor, IVT, and contraction theorems survived over the new classes (`Semiring`/`CommRing`/`OrderedRing`/`OrderedField`).
- **`a56b0a5d8` (`lib/std/analysis/field.hthr`):** Temporary pilot replaced cleanly by `bound.hthr`, `nearby.hthr`, `derivative.hthr`.
- **`db3c99c3f` (`lib/native/examples/counting.hthr`, formerly S-07 — REMOVED in opponent pass):** Created post-cutover in `f1d5c2216` as temporary boilerplate and obsoleted in the same commit stack (`b1bf225f7` + `a92e6260e`) when native examples moved to `while`/`for` + `register omega`.
- **`8f13bc634` (`imperative.rs`/`decreases_acc.rs` loop tests):** Migrated cleanly to `crates/k1-cli/tests/loops.hthr` (224L) + `diagnostics.rs`.
- **`f605c28f9` (`k1-arena/src/reduce.rs`):** Replaced by lazy evaluator `value.rs` + `k1-corpus/tests/damage.rs`.
- **`21f1a8fd7` (110 files, `-20,430` lines):** Library modernization (net `-4` trivial helpers).
