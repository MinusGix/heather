# K1 Full Cutover Plan (2026-12-20)

This plan lays out the concrete, staged sequence to promote the **K1 stack** (`42,998` Rust `src/` LOC across 15 zero-dep `#![forbid(unsafe_code)]` crates) to Heather's primary toolchain and retire the legacy `crates/{kernel,syntax,elab}` stack (`284,602` `src/` LOC alone, plus `cache`/`cli`/`run`/`export`/`linked`/`lsp`/`web`/`numeral`/`sat`).

**Guiding rule:** Preserve a clean before/after performance & verification record (already captured in `crates/k1-bench/SCALE_REPORT.md`, `crates/k1-arena/SCALE_RESULTS.md`, and `docs/research-tree-map.md`), keep `crates/core-kernel` (**K0**) untouched as our verified anchor, and cut over **cleanly** rather than dragging legacy 930k-LOC workarounds into K1.

---

## 1. Where K1 Stands Today (`cb8ce340a`)

| Area | Status | Remaining before cutover |
|---|---|---|
| **Kernels (`k1`, `k1-arena`, `k1-k0-check`)** | Complete (`8.14M decls/s` @ 100k, `59 ns` rewind, `eta`-structs/`StructProj`, CBN contract, `K1\0\x02`, `num/arena` `3.41×`, `core/arena` `3.30×`) | None (blocking); keep K0 untouched |
| **Parser (`syntax-v2`)** | Complete (`3.7k` LOC, `1,816/1,816` legacy `lib/` round-trip, `53.5 MB/s`) | None |
| **Elaborator (`elab-v2-arena`) & Modules (`k1-modules`)** | Cutover decisions **#1, #3, #4, #5, #6** landed (`IT`); `full_c0` `11.07×` & `full_num` `10.30×` faster cold (`IM`); 150-binder telescopes | **#2** (`priv` / selective `export` / `interface fn` — in flight in **JH**) |
| **Proof Producers (`k1-omega`, `k1-tactics`)** | `le_unique`, `int_omega`, `cutsat`, `rat_ring`, balanced `calc`, CDCL-cutoff `live.bool` (`1,758×`), `TacRunner` v2 | None blocking cutover; expand live tactics post-cutover |
| **Daily-Driver CLI (`k1-cli`)** | Decision **#7** landed (`IV`): `check --cache/--deny-axioms/--json`/dirs, `gc`, `fmt` dirs, multi-`--export`/`--opt`/`--target` `build`, `replay --json` | Alias/promote `heather-k1` → `heather` in Phase 3 |
| **Codegen & Owned (`k1-codegen`, `k1-owned`)** | Freestanding C99 + opt-in GC (`226`-decl self-replay static ELF green); `16/16` byte-identical GCC `14.2.0` `-O2` kernels (`sum` arbitrary-length RIP proof) | Extend arbitrary-length RIP proofs & GCC `15.x` support post-cutover |
| **Stdlib Corpus (`k1-corpus/full/`)** | `full/core` `98.8%` (`230/230` thms), **`full/num` `100.00%` (`1,012/1,012`)**, **`full/data` `100.00%` (`772/772`)**, `full/tactic_engines` `99.2%` (`711/717` → **JI** `100%`), `full/c0` `79.9%` (`608/761` → **JI**) | Promote out of `crates/k1-corpus/full/` into real top-level `std/` |
| **Lean 4.19.0 Metatheory (`lean/k1/`)** | `866/866` public thms, `10,001` decls audited, `0/6,707` `Classical.choice` (**JJ** active) | Independent track; does not block toolchain cutover |

---

## 2. Legacy `lib/` Triage (`1,816` files, `~930k` LOC)

Do **not** mechanically port 766 legacy elaborator tests or 367 legacy x86 lowering proofs into K1 before cutting over:

| Bucket | Legacy files / LOC | Cutover Disposition |
|---|---:|---|
| **Tier 1 — Core Stdlib (PROMOTE NOW)** | `std/{core,num,data,tactic}` core (`~55` files ported at `99–100%`) | Promote `crates/k1-corpus/full/{core,num,data,tactic,tactic_engines}` into a real, clean **`lib/`** (or **`std/`**) checked directly by `heather-k1 check --cache --deny-axioms`, wired with **JH**'s `priv` / selective `export` facades (`common.hthr`, `data.hthr`, `numbers.hthr`, `tactics.hthr`)! |
| **Tier 2 — Math & Everyday Stdlib (PORT NEXT)** | `std/{algebra,analysis,bitvec,itree,parser,relation,text,algo}` (`~83` files, `36.5k` LOC) + remaining `std/num` floats/P3109 (`~26` files) | Port cleanly into K1 right after Tier 1 cutover so math & programming resume immediately on K1 (leveraging Decisions #1–#6 so K1 code stays ~1.5–2× shorter than legacy!). |
| **Tier 3 — Self-Hosting & Native (RETARGET)** | `lib/c0` (`74` files, `174k` LOC), `lib/lang` (`182` files, `125k` LOC), `lib/native` (`367` files, `252k` LOC), `std/{arch,crypto,machine,os}` (`72` files, `39k` LOC) | Keep `full/c0` evolving into **K1-in-K1** (`selfcheck/` + verified native backend) and grow `k1-owned` + `k1-codegen` directly on K1 instead of carrying legacy DeLaM/W-type proofs. Archive legacy `lib/` on a git tag (`legacy-k0-archive`) before deleting! |
| **Tier 4 — Legacy Tests (REPLACE, DO NOT PORT)** | `lib/_tests` (`766` files, `117k` LOC) | Retire with legacy `crates/elab`; replace with focused K1-native integration suites. |

---

## 3. Four-Phase Cutover Sequence

### Phase 1 — Gate Green & Close Decision #2 *(in flight right now)*
- **JG:** Confirm 16/16 K1 crates pass `cargo test` + `clippy -D warnings` + full 74/74-curve `--scale-suite` on `cb8ce340a` (with GCC `14.2.0` covering `k1-owned` & `k1-cli`).
- **JH:** Land Cutover Decision #2 (`priv` + selective `export` + module-opaque `interface fn` in `elab-v2-arena` & `k1-modules`).
- **JI:** Land `full/tactic_engines` `717/717` (`100%`) and `full/c0` Wave 6 (`700+/761`).

### Phase 2 — Freeze Legacy Archive & Promote K1 `std/`
1. Create an annotated git tag (e.g. `legacy-final-2026-12`) preserving the entire legacy `crates/{kernel,syntax,elab,cache,cli,run,export,linked,lsp,web}` + `lib/` + final legacy vs K1 benchmark snapshot (`docs/kernel/k1-vs-legacy-perf-record.md`) so nothing is ever lost.
2. Promote the verified K1 libraries (`core`, `num`, `data`, `tactic`, `tactic_engines`) into a clean top-level **`std/`** (using real `export`/`priv`/`interface fn` facades from **JH**, qualified headers from **IT**, and prelude operator classes) verified end-to-end by `heather-k1 check --cache --deny-axioms std/`.
3. Wire `scripts/test` (and CI / `scripts/master-status`) to run the K1 16-crate workspace + `std/` as the default fast green gate.

### Phase 3 — Swap Primary Binary & Delete Legacy Crates
1. Promote `heather-k1` (`crates/k1-cli`) to the `heather` binary (keeping `heather-k1` alias if helpful during transition).
2. Remove legacy workspace members (`crates/{kernel,kernel-lib,syntax,elab,elab-lib,elab-unit,cache,cli,run,export,linked,lsp,web,numeral,sat}` and legacy `lib/`) in a single clean, reviewable commit (keeping `crates/core-kernel` **K0** + `crates/k1-k0-check` + `lean/k1/` intact!).
   - Expected workspace drop: **`~350k+` Rust LOC → `~48k` Rust LOC** (including K0), cold `cargo build` & `cargo test` drops from minutes to **seconds**.
3. Update `AGENTS.md`, `CLAUDE.md`, `README.md`, and `docs/proof-guide.md` for K1-first authoring.

### Phase 4 — Post-Cutover Horizon (Back to Math & Systems!)
- Port **Tier 2** (`std/{algebra,analysis,bitvec,itree,parser,relation,text}` + binary floats / P3109) natively in K1.
- Scale **K1-in-K1** (`selfcheck/` → real self-hosted elaborator/checker) and **arbitrary-length `k1-owned` RIP proofs** (`1/16 → 16/16` + GCC `15.x` support).
- Close the final `lean/k1/` unconditional `¬K`/`¬UIP` obligations (already at `866/866` public theorems).

---

## 4. Settled Sign-Offs (2026-12-20)

Approved by Minus for Phase 2–3 execution:
1. **1A — Archive tag + single-commit legacy deletion:** Create annotated tag `legacy-final-2026-12` + record permanent `docs/kernel/k1-vs-legacy-perf-record.md`, then delete legacy `crates/{kernel,kernel-lib,syntax,elab,elab-lib,elab-unit,cache,cli,run,export,linked,lsp,web,numeral,sat}` cleanly in one commit (`~350k → ~48k` Rust LOC).
2. **2A — Keep `crates/core-kernel` (K0) + `crates/k1-k0-check`:** Retained in the workspace as the `5.7k`-LOC zero-dep verified anchor & differential parity suite.
3. **3A — Replace `lib/` in place:** After tagging `legacy-final-2026-12`, replace top-level `lib/` with the promoted K1 `lib/std/{core,num,data,tactic}` + `lib/c0/` (using real `export`/`priv`/`interface fn` facades), referencing archived legacy `.hthr` files via `git show legacy-final-2026-12:...` when porting Tier 2 math (`algebra`, `analysis`, `bitvec`, `floats`).
