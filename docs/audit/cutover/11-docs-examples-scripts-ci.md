# Area 11: Documents, Examples, Scripts, and CI

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`; note `.heather/config.toml` deleted 1 commit later in `4f56c441b`)
- **Ledger coverage:** 93 / 93 files (`23,305` lines: 3 `examples/readme/**` + 90 `scripts/**`, 0 unread) + whole-repo audit of `.github/workflows/web.yml`, `examples/**`, `book/**`, `docs/**`, `web/**`, `README.md`, `PRINCIPLES.md`, `.heather/config.toml`, `work/**`.
- **Opponent pass:** 13 findings challenged (`D-01..D-13`); **0 full findings removed** (**1 sub-claim disproved/removed** on `D-08`: `book.toml` DOES exist at repo root both before and after cutover), **5 reclassified** under strict A–F taxonomy (`D-01`: B → A; `D-04`: B → A; `D-05`: D/C → E/D; `D-07`: split A + C; `D-11`: A/E → A), **8 confirmed** (and `D-13` strengthened by discovering legacy `crates/cli/tests/cli_spec.rs`).

---

## Findings

### D-01 — `scripts/sentinel` is broken on K1 (zero green master records since 2026-12-19) and `scripts/test-sentinel.py` was dropped from `scripts/test`
- **Class:** A (opponent pass reclassified B → A: no settled decision to drop or rebuild `scripts/sentinel`; omitted even from `issues/k1-legacy-scripts.md`)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** `scripts/sentinel` (759L) ran `scripts/test`, published `.hmi` caches, ran `relocation_audit`, and updated `origin/claude/sentinel-status`; `scripts/test:105` ran `python3 scripts/test-sentinel.py`.
- **What happens today:** `scripts/sentinel` (unchanged) crashes on K1 in 5 ways: (1) line `427` builds deleted `-p heather-cli`; (2) lines `436-437` pass removed `--limits`, `--cache-dir`, `-L`; (3) line `419` prepends legacy `theorem sentinel_shift(n: Nat): n = n { refl }` to `lib/std/core/logic.hthr`; (4) line `79` scans legacy `*.hmi` stores; (5) lines `166-176` read `target/test-target-timings-full.tsv` (never written by `scripts/run-test-binaries`). Live `origin/claude/sentinel-status:latest.json` confirms `last_green` is still pre-cutover `2b4e84cc7a7b` (`2026-12-19`), while `2026-12-22` crashed in `relocation_audit` and `2026-12-23` crashed in `bisect` (`FileNotFoundError: crates/k1-owned/Cargo.toml`). `scripts/test:45-46` dropped `test-sentinel.py`.
  - Searches: (1) `git grep -n "scripts/sentinel" crates/ scripts/ .github/` → no K1 replacement; (2) `git grep -n "test-sentinel" crates/ scripts/ .github/` → 0 hits; (3) direct read of `scripts/sentinel:79,166-176,418-437` and `origin/claude/sentinel-status:latest.json`.
- **Who used it:** Every session startup (`AGENTS.md:3-5`, `CLAUDE.md:3-5` require reporting `scripts/master-status`).
- **Why it matters:** Every agent and contributor sees stale pre-cutover red master status because the sentinel itself is broken.
- **How to get it back:** Port `scripts/sentinel` to K1 (`heather-k1-cli`, `target/k1-cache`, `target/test-times.json`, remove `relocation_audit`) and re-add `test-sentinel.py` to `scripts/test` (size: small–medium).
- **How sure:** Certain.

### D-02 — `.github/workflows/web.yml` permanently skips the `page` job and omits `examples/**`, `book/**`, `docs/**`, `README.md`, `scripts/run-test-binaries`, and `scripts/capped` from `paths:`
- **Class:** C (partly there: gained a real `workspace` job running `clippy` + `scripts/test`, which legacy CI lacked, while permanently skipping `page` and missing its own script/front-door path triggers)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** `.github/workflows/web.yml` (87L) ran `scripts/web-build --site` and Playwright/Node `web/test/{progress,smoke,browser,measure}.mjs` on every master push.
- **What happens today:** `.github/workflows/web.yml:36-38,53` gates `page` on `test -f crates/web/Cargo.toml` (always false, permanently skipped), while `paths:` (lines `14-26`) watches dead `web/**` / `scripts/web-build` and omits `examples/**`, `book/**`, `docs/**`, `README.md`, `scripts/run-test-binaries`, `scripts/test-run-test-binaries.py`, and `scripts/capped` (all exercised by `scripts/test` and `front_door.rs`).
  - Searches: direct read of `.github/workflows/web.yml:14-53` and `git ls-tree -r --name-only HEAD -- .github/`.
- **Who used it:** Automated CI on `master`.
- **Why it matters:** Edits to `scripts/run-test-binaries`, `scripts/capped`, `examples/first-steps/`, or `README.md` bypass CI completely, and `page` is silently dead.
- **How to get it back:** Add the missing `paths:` globs to `.github/workflows/web.yml` (size: small, ~5 lines).
- **How sure:** Certain.

### D-03 — `scripts/test` dropped 7 of 9 preflight checks, collapsed `--fast`/`--pr`/`--long`, and narrowed `fmt --check` to `lib` only
- **Class:** C (partly there; note single-lane testing was later ratified post-baseline in `0ff1ebce7`)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** `scripts/test` (638L, lines `99-128`) ran 9 preflight checks (including `check-tree-sitter-inventory.js`, `test-sentinel.py`, `lib-closures`, `wasm32-wasip1` check) and `crates/syntax/tests/fmt.rs:391` checked formatting across `lib`, `examples`, and `crates`.
- **What happens today:** `scripts/test` (100L) keeps `test-master-status.py` and `test-run-test-binaries.py`, drops the other 7 preflights (3 of which — tree-sitter inventory drift, `test-sentinel.py`, and orphan-module checks — remain unported), runs `heather fmt --check lib` only (`line 48`, omitting `examples/first-steps/`, `examples/compiler-sketch/`, `book/src/examples/`, `crates/**/*.hthr`), and checks `lib/{c0,k1,x86}/entry.hthr` by entry file instead of directory.
  - Searches: (1) `git grep -n "check-tree-sitter" crates/ scripts/ .github/` → never called by `scripts/test`/CI; (2) `git grep -n "fmt --check" crates/ scripts/ .github/` → `scripts/test:48` (`lib` only); (3) direct read of `scripts/test`.
- **Who used it:** Every local and CI test run.
- **Why it matters:** Tree-sitter keyword drift, sentinel regressions, and unformatted examples/corpus files slip past `scripts/test`.
- **How to get it back:** Widen `fmt --check` to include K1 examples/book/corpus (small) and restore tree-sitter inventory + sentinel tests once ported (small).
- **How sure:** Certain.

### D-04 — 60 of 78 surviving legacy files in `scripts/` on `origin/master` are broken or orphaned shells
- **Class:** A (opponent pass reclassified B → A: `issues/k1-legacy-scripts.md` is an open undecided issue listing only 8 items; 60+ surviving files fail on deleted crates/flags/paths)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** All 90 files in `scripts/` worked against the legacy toolchain.
- **What happens today:** 12 bench/timings scripts were retired in `1d93ee12f` (`D-05`), 17 work on K1 (`test` weakened in `D-03`), 1 (`import-llvm-sched`) is standalone with deleted consumers, and **60 surviving legacy files** fail or are orphaned: `fmt`, `package-release`, `warm-release-cache`, `web-build`, `zed-dev-extension`, `check-tree-sitter*` (2), `export-recheck`, `k0-{5,bytes-level,owned-concrete,owned-optimized}-verify` (4), `linked*` (2), `lexer-probes`, `lib-closures`, `bytes-level-compare*` (5), `owned-pin/*` (5), `float-conformance/*` (8), `hol-import/*` (12), `showcase`, `relational-context-demo`, `measure-x86-conv-miss`, `lrat-probes` + tracked `.pyc`, `p3109-tables`, `sha2-vectors`, dead `.mjs` test runners (5), `sentinel` + `test-sentinel.py`.
  - Searches: (1) `git grep -nE 'heather-(cli|elab|kernel|syntax|export|linked|lsp|web)' scripts/` → 18+ top-level scripts; (2) `git grep -nE 'export-k0|compile-owned|compile-x86|web-bundle|--limits|--cache-dir' scripts/` → verified across all 8 spot-checked scripts.
- **Who used it:** Contributors and release/verification workflows.
- **Why it matters:** Over half of `scripts/` is a minefield of scripts that crash immediately on removed crates and flags.
- **How to get it back:** Port the still-needed scripts (`fmt`, `package-release`, `sentinel`, `check-tree-sitter`, `float-conformance`) and delete the rest (archived on `legacy-final-2026-12`) (size: small–medium).
- **How sure:** Certain.

### D-05 — 12 legacy benchmarking and timings scripts retired and replaced by `scripts/perf` + `scripts/perf.html`
- **Class:** E (`scripts/perf` + `scripts/perf.html` replace `bench`, `bench-frontend`, `bench-modules`, `bench-probes`, `bench-proofs`, `perf-web.html`, `probe-whnf-sharing`, `timings`) + D (explicit retirement in Minus's commit `1d93ee12f`, *"The tools for the previous toolchain are in the tag legacy-final-2026-12"*, covering `bench-native`, `bench-pack`, `bench-regex`, `bench-remote`)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** 12 specialized benchmark/timing scripts + `scripts/perf-web.html`.
- **What happens today:** Unified `scripts/perf` (940L) + `scripts/perf.html` (331L) covers check/slope/diff/why/callgraph profiling; native binary/pack/regex runtime benchmarks have no `scripts/perf` integration yet (cross-ref P-10, S-06).
- **How to get it back:** Leave retired; update dangling doc references in `docs/native/*.md` (small).
- **How sure:** Certain.

### D-06 — `.heather/config.toml` unread at `39bdada87`, with 3 of 6 `[x]` tasks broken (resolved as Class D in `4f56c441b`)
- **Class:** A (at pinned `39bdada87`; explicitly retired as Class D one commit later in `4f56c441b`: *".heather/config.toml claimed to limit every run, and nothing reads it"*)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** `.heather/config.toml` enforced `limits = "dev"` and wired 6 `[x]` tasks.
- **What happens today (at `39bdada87`):** Ignored by K1 CLI (`issues/k1-legacy-scripts.md:15`), and 3 of 6 `[x]` tasks (`fmt`, `linked`, `closures`) pointed to broken scripts. Deleted in `4f56c441b`.
- **How sure:** Certain.

### D-07 — All 80 legacy `.hthr` files in `examples/` (including all 3 `examples/readme/` files) fail on K1; ergonomic regression in `examples/first-steps/sums.hthr`
- **Class:** A (80 broken legacy `.hthr` files; `issues/k1-legacy-examples-and-web.md:14` is an undecided proposal) + C (`examples/first-steps/sums.hthr` ergonomic regression vs `examples/readme/sums.hthr`)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** All 80 legacy `.hthr` example files checked/built; `examples/readme/sums.hthr:8-22` used `fn Nat::triangle(self n: Nat)`, `k.triangle()`, `Zero => refl`, and a 2-step `calc` closing with `ring(k.triangle_closed())`.
- **What happens today:** 11 new K1 `.hthr` files (`examples/first-steps/` + `examples/compiler-sketch/`) check via `front_door.rs:119-133`, while all 80 legacy `.hthr` files fail (`examples/README.md:35`). `examples/first-steps/sums.hthr:4-28` drops `self`-receiver syntax, adds a 7-line helper `theorem next` with a 3-step `calc` (`by ring`, `by rw(h)`, `by ring`), and writes `Zero => { have base: 2 * 0 = 0 * (0 + 1) := by ring; base }`. (`examples/readme/` and `examples/function-ir/` also lack directory `README.md` banners.)
- **Who used it:** New users browsing `examples/`.
- **Why it matters:** `sums.hthr` is a concrete showcase of K1's `Nat` `ring(h)` gap (T-12), and 80 broken legacy files sit beside 11 working ones.
- **How to get it back:** Move the 80 broken files under `examples/legacy/` (small); restore `ring(h)` on `Nat` (T-12) so `sums.hthr` returns to its crisp legacy form.
- **How sure:** Certain.

### D-08 — `book/`: 11 of 13 prose chapters still document the legacy toolchain behind a banner
- **Class:** B (settled deferral recorded in HEAD commit `39bdada87`, `issues/k1-book-revision.md:22-26`: *"After the notation settles, which Minus decided on 2026-12-23."*; opponent pass disproved/removed the sub-claim about missing `book.toml` — `book.toml` exists at repo root both before and after cutover)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** All 13 prose chapters in `book/src/` documented the active legacy toolchain.
- **What happens today:** `book/src/README.md`, `book/src/getting-started.md`, and `book/src/examples/language_tour.hthr` are updated and gated by `front_door.rs`; the other 11 chapters (`advanced/metaprogramming`, `language/*` [5], `proofs/*` [3], `reference/*` [2]) carry a `> **Previous toolchain.**` banner and describe removed syntax/tactics/CLI commands.
- **Who used it:** New users reading the Heather book.
- **Why it matters:** Deliberately queued behind notation settling; readers must skip 11 of 13 chapters until then.
- **How to get it back:** Rewrite the 11 chapters once notation settles per `issues/k1-book-revision.md` (size: medium–large).
- **How sure:** Certain.

### D-09 — `docs/diagnostics/` (25 files) is completely orphaned
- **Class:** A (no settled drop or rebuild decision; cross-ref M-01, C-06)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** Embedded into `heather explain` via `crates/cli/src/explain.rs:28-52` and gated by `crates/cli/tests/explain.rs`.
- **What happens today:** All 25 `.md` files sit unchanged without a legacy banner, referenced by zero crates or scripts.
- **How to get it back:** Re-wire to K1 error codes + `heather explain` (M-01) or archive under `docs/archive/` (size: small to archive, medium to wire).
- **How sure:** Certain.

### D-10 — `docs/showcase/` (43 files) is completely orphaned and unchecked
- **Class:** A (no settled drop or archive decision; `docs/README.md:57` still advertises it as *"Checked example programs (`showcases.tsv` lists them)"*)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** 33 `.hthr` files + `showcases.tsv` + 9 `.md` files gated by `showcase_calculator.rs`, `cli/tests/showcase.rs`, `scripts/perf`, `scripts/check-tree-sitter`, and `scripts/showcase`.
- **What happens today:** Zero Rust tests check `docs/showcase/`, `scripts/showcase` is broken (`-p heather-cli`), and all 43 files sit unchecked.
- **How to get it back:** Port key showcases to K1 or move `docs/showcase/` to `docs/archive/` and fix `docs/README.md:57` (size: small to archive, medium to port).
- **How sure:** Certain.

### D-11 — `web/` (25 files) and 4 of 5 tutorial worlds are broken and unchecked
- **Class:** A (opponent pass reclassified A/E → A: `issues/k1-legacy-examples-and-web.md:14,20` is undecided; cross-ref E-07, E-08)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What happens today:** `web/README.md` still instructs running broken `scripts/web-build` and deleted `cargo test -p heather-web --test worlds`; `front_door.rs:116` checks only `propositions.hthr` while the other 4 worlds fail on K1.
- **How to get it back:** Port the 4 worlds (small) and rebuild `crates/k1-web` (E-06) or banner/archive `web/`.
- **How sure:** Certain.

### D-12 — Widespread doc rot: 943 broken local links in 52 non-archive docs (including 3 new K1 docs), stale `PRINCIPLES.md`, 19/44 stale `work/` handoffs, and tracked `.pyc`
- **Class:** A (violates `CLAUDE.md:152-155` docs hygiene rule)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What happens today:**
  - Independent scan of all non-archive `docs/*.md` found **52 files / 943 broken local links** (`docs/research-tree-map.md` alone has 189; 293 of 444 non-audit `docs/` files cite removed crates).
  - **3 brand-new K1 docs have broken links:** `docs/kernel/k1-fast-kernel-design.md:84` and `docs/native/rattle-x86-model-design.md:117` link to deleted `../../crates/k1-arena/src/reduce.rs`, and `docs/kernel/k1-vs-legacy-perf-record.md:104` links to deleted `../../crates/k1-bench/SCALE_REPORT.md`.
  - `PRINCIPLES.md` (linked first in `docs/README.md:10`) still describes `bytes_level_replay.hthr`, `owned fn`, `heather lift-obj`, `heather audit-obj`, `bv_omega`, `cs_grind`, `induct_grind` in the present tense.
  - **19 of 44** non-README `work/*.md` handoffs still cite removed crates/CLI/syntax; `scripts/__pycache__/lrat-probescpython-313.pyc` is tracked in git.
- **Why it matters:** Contributors and agents reading `PRINCIPLES.md`, `docs/README.md`, or `work/` hit dead links and contradictory instructions.
- **How to get it back:** Fix the 3 K1 doc links, update `PRINCIPLES.md` and `docs/README.md`, remove the tracked `.pyc`, and add a local-link check across `docs/` (size: small–medium).
- **How sure:** Certain.

### D-13 — `README.md` shrunk 304L → 50L; `front_door.rs` covers 5 front-door docs vs legacy repo-wide `cli_spec.rs`
- **Class:** C (partly there: `front_door.rs` runs live commands/code/link checks on 5 core docs — stronger per file — while losing repo-wide CLI command checking across all non-archive `.md` files)
- **Area:** 11 (Documents, examples, scripts and CI)
- **What you could do before:** `crates/cli/tests/cli_spec.rs:28-38` parsed every `heather ...` command across all non-archive `.md` files repo-wide (`CLAUDE.md`, `AGENTS.md`, `README.md`, `PRINCIPLES.md`, `docs/**`, `crates/**`, `examples/**`), alongside `crates/cli/tests/readme.rs`.
- **What happens today:** `crates/k1-cli/tests/front_door.rs:6,11,141,156` checks only 5 docs (`README.md`, `book/src/README.md`, `book/src/getting-started.md`, `examples/README.md`, and the K1 top half of `docs/proof-guide.md`), leaving `PRINCIPLES.md`, `docs/README.md`, `docs/trust-base.md`, and `book/` chapters 2–13 unchecked.
- **How to get it back:** Add a lightweight repo-wide link + CLI-command checker across non-archive K1 docs (size: small).
- **How sure:** Certain.
