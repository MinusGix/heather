# K1 vs Legacy Heather — Pre-Cutover Performance & Size Record (2026-12-20)

Recorded at `master` **`9da64b2e3`** ahead of archive tag **`legacy-final-2026-12`** and Phase 2–3 retirement of legacy `crates/{kernel,syntax,elab,...}` (`1A + 2A + 3A` in [k1-cutover-plan.md](k1-cutover-plan.md)).

---

## 1. Codebase Size (`src/` Rust LOC)

Every K1 crate and `core-kernel` enforces `#![forbid(unsafe_code)]` with **zero external runtime dependencies**.

| Component | Legacy Crate(s) | Legacy `src/` LOC | K1 Crate(s) | K1 `src/` LOC | Reduction |
|---|---|---:|---|---:|---:|
| **Kernel(s)** | `crates/kernel` | 58,910 | `crates/k1` (3,398) + `crates/k1-arena` (5,072) | 8,470 | **6.96×** |
| **Parser** | `crates/syntax` | 20,768 | `crates/syntax-v2` | 3,716 | **5.59×** |
| **Elaborator** | `crates/elab` | 204,924 | `crates/elab-v2-arena` | 10,523 | **19.47×** |
| **Core Compiler Subtotal** | `kernel` + `syntax` + `elab` | **284,602** | `k1` + `k1-arena` + `syntax-v2` + `elab-v2-arena` | **22,709** | **12.53×** |
| **Modules & Cache** | `crates/cache` | 11,468 | `crates/k1-modules` (2,151) + `crates/k1-store` (289) | 2,440 | **4.70×** |
| **CLI** | `crates/cli` | 75,014 | `crates/k1-cli` | 964 | **77.82×** |
| **Tactics, Omega, Derive** | *(embedded in `elab`/`sat`)* | *(above + 453)* | `k1-tactics` (4,081) + `k1-omega` (2,892) + `k1-derive` (761) | 7,734 | — |
| **Codegen & Verified Owned** | `crates/linked` (1,394) + `crates/run` (2,613) | 4,007 | `k1-codegen` (2,086) + `k1-owned` (3,966) | 6,052 | — |
| **Other Legacy Crates** | `lsp` (4,486), `export` (3,300), `web` (2,391), `numeral` (272) | 10,449 | `k1-bench` (2,893) + `k1-k0-check` (416) | 3,309 | — |
| **Retired Legacy Total** | 15 crates | **385,993** | — | — | — |
| **K1 Stack Total** | — | — | 14 K1 crates (excl. `k1-corpus` `.hthr`) | **43,208** | **8.93×** |
| **Post-Cutover Workspace** | — | — | 14 K1 crates + `crates/core-kernel` (K0, 5,706) | **48,914** | **7.89×** |

---

## 2. Ported Library Conciseness (`.hthr` LOC)

Nominal `IndBlock`, `eta`-structs (`StructProj`), negative `CoIndDecl`, and cutover decisions #1–#7 let K1 express the exact same proved libraries in ~1.4–1.9× fewer lines with zero axioms and zero `sorry`:

| Library Suite | Legacy LOC | K1 LOC | Mapped Coverage | K1 Globals |
|---|---:|---:|---:|---:|
| `lib/std/core` (`12/12` files) | 2,587 | ~1,800 | **397/402 (`98.8%`; `230/230` thms `100%`)** | 607 |
| `lib/std/num` (`8/8` core files) | 9,176 | 4,860 | **1,012/1,012 (`100.00%`)** | 1,416+ |
| `lib/std/data` (`16/16` files) | 8,311 | 6,140 | **772/772 (`100.00%`)** | 1,908 |
| `lib/std/tactic` engines (`7/7` files, `JI`) | 9,681 | 9,108 | **717/717 (`100.00%`)** | 1,857 |
| `lib/c0` (`21` core files, `JI`) | — | — | **681/761 (`89.5%`, `13/21` files `100%`)** | 2,429 |

---

## 3. Measured K1 Performance (Release Mode)

### A. Unified Microbenchmarks (AMD Ryzen 7 5700X, rustc 1.97.1, `cargo run --release -p heather-k1-bench -- --unified`)
- **`k1-arena` 100k defs:** **`8.14M decls/s`** (`12.281 ms`, `18.6 MiB` RSS, **`59 ns`** O(1) `checkpoint`/`rewind`)
- **`elab-v2-arena` 100k defs:** **`2.46M decls/s`** (`40.580 ms`, `61.3 MiB` RSS, rollback `8.52 µs`)
- **`syntax-v2` Wave 1+2:** **`53.51 MB/s`** (`3.7 MiB` RSS; `1,816/1,816` legacy `lib/` round-trip)
- **`k1-modules` 100 files:** **`25.88 ms`** cold / **`8.03 ms`** warm / **`9.09 ms`** opaque edit
- **`k1-store` (`K1DB`) 100k open:** **`3.78 ms`** (`133k` fuzz cases, 0 panics)
- **`k1-omega` 100 solve+emit:** **`3.72 ms`** (`101.85 ms` kernel check)

### B. Full Real-Library Build & Replay Benchmarks (AMD Ryzen 7 5700X, post-**IM** @ `d246a1190`, uncontended release)
*(Compare against legacy cloud snapshot `perf/snapshots/2026-11-11T093145Z-cloud.json`: `crates/cli/tests/library.rs` took `537.84 s` wall / `1,181.4 s` CPU; cold legacy `cargo` dev-compile took `323 s`.)*

| Suite | Globals | Cold (pre-IM → post-IM) | Warm | Opaque Edit | Wire Replay |
|---|---:|---:|---:|---:|---:|
| `full_core` | 607 | `712 → 265 ms` (**2.69×**) | 20.7 ms | 33.1 ms | 188.2 ms |
| `full_tactic` | 698 | `311 → 133 ms` (**2.34×**) | 13.5 ms | `82.6 → 39.6 ms` | 81.8 ms |
| `full_tactic_engines` | 1,072 | **143.3 ms** | 19.5 ms | 37.3 ms | 27.1 ms |
| `full_data` | 889 | `1,506 → 579 ms` (**2.60×**) | 19.2 ms | `117 → 75.6 ms` | 298.2 ms |
| `full_num` | 1,380 | `10,414 → 1,011 ms` (**10.30×**) | 36.0 ms | `3,260 → 535 ms` (**6.09×**) | 1,181.7 ms |
| `full_c0` (25 mods) | 1,838 | `42,177 → 3,810 ms` (**11.07×**) | 66.4 ms | `787 → 530 ms` | 934.1 ms |

### C. Adversarial `mathlib4 × 100` Scaling (`crates/k1-bench/SCALE_REPORT.md`, Cloud AMD EPYC 9V74, `IN → IZ`)
- **0 RSS flags, 0 BYTES flags** across all 68 completed 4-point (`N/2N/4N/8N`) curves.
- `live.bool` (8 atoms): **`1,060.52 → 0.603 ms` (`1,758×`)**, peak RSS `95.6 → 5.1 MiB` (`p = 3.015 → −0.167`).
- `linarith`: **`6.84×`** (`p = 1.668 → 0.891`, 64 steps in `2.57 ms`) | `calc`: **`2.99×`** (64 steps in `16.29 ms`).
- `num/arena`: **`3.41×`** (`p = 1.576 → 1.088`, `319.1 ms`) | `core/arena`: **`3.30×`** (`56.9 ms`) | `data/arena`: **`2.43×`** (`136.7 ms`) | `tactic/arena`: **`1.88×`** (`46.9 ms`).
- `dag/arena` (`4,096` decls): **`p = 1.006`** (`28.6 ms` → **139.7 s linear projection at 20,000,000 declarations** on a single core).

---

## 4. Verification & Trust Record
- **K0 ↔ K1 ↔ K1-arena differential parity:** `46/46` parity suite (1 pinned `Empty` delta).
- **Lean 4.19.0 Metatheory (`lean/k1/`, *cloud-verified*):** **`925/925` public theorems**, 43 modules, **`10,227` declarations audited**, `0` warnings, `0` `sorry`, `0` project axioms, **`0/6,933` `Classical.choice`** across `Gpd*`/`Raw*`/`Nominal`.
- **Native codegen & verified owned (`k1-codegen`, `k1-owned`):** `226`-decl / `8,883`-node `K1\0\x02` self-replay static ELF green; `16/16` byte-identical hot `.text` to GCC `14.2.0` `-O2`, `1,618/1,618` single-byte `.text` flips rejected, arbitrary-length RIP-driven `sum` proof (`13 + 5n` steps).

### JN pre-tag gate on `2618d7fda` (2026-12-21 UTC)

**Gate blocked.** The 16 crates had **881 passed, 2 failed and 18 ignored** on the unmodified master commit. The 15 non-corpus crates passed all enabled tests. The 16-crate Clippy command exited 101. A separate run excluding only `heather-core-kernel` passed for all 15 K1 crates, including corpus. Both used `--no-deps --all-targets` and `-D warnings`.

The Cloud VM ran GCC 14.2.0 (Debian 14.2.0-19), rustc 1.100.1 and Clippy 0.1.100. Tests used four threads with a partially warm Cargo cache. The first command was interrupted during `heather-k1-owned`. The warm resume reran that crate in full alongside store, tactics and syntax, then ran the earlier packages’ doctests. Counts include doctests and exclude the superseded owned results. The separate corpus run stopped at wave7. A follow-up with `--no-fail-fast --test wave8 --test wave9` covered both remaining targets. Wave9 and wave10 passed.

| Crate | Passed | Failed | Ignored | Clippy |
| --- | ---: | ---: | ---: | --- |
| `heather-core-kernel` | 30 | 0 | 0 | Fail |
| `heather-elab-v2-arena` | 230 | 0 | 2 | Pass |
| `heather-k1` | 55 | 0 | 0 | Pass |
| `heather-k1-arena` | 67 | 0 | 1 | Pass |
| `heather-k1-bench` | 11 | 0 | 0 | Pass |
| `heather-k1-cli` | 29 | 0 | 0 | Pass |
| `heather-k1-codegen` | 68 | 0 | 3 | Pass |
| `heather-k1-corpus` | 38 | 2 | 9 | Pass |
| `heather-k1-derive` | 22 | 0 | 0 | Pass |
| `heather-k1-k0-check` | 43 | 0 | 0 | Pass |
| `heather-k1-modules` | 52 | 0 | 0 | Pass |
| `heather-k1-omega` | 82 | 0 | 1 | Pass |
| `heather-k1-owned` | 16 | 0 | 0 | Pass |
| `heather-k1-store` | 6 | 0 | 0 | Pass |
| `heather-k1-tactics` | 47 | 0 | 1 | Pass |
| `heather-syntax-v2` | 85 | 0 | 1 | Pass |
| **Total** | **881** | **2** | **18** | **15 pass, 1 fail** |

#### 🔴 ALSO FAILING ON MASTER

All failures below occurred at `2618d7fda` before any source changes.

- Both corpus failures were `decls.len()` assertions for `termination.hthr`. Wave7 found **102** and expected **100** (`crates/k1-corpus/tests/wave7.rs:99`). Wave8 found **106** and expected **104** (`wave8.rs:137`).
- Clippy reported six errors under `crates/core-kernel/src/`. The deprecated `fetch_update` call is at `check.rs:1379`. Five collapsible `if` statements are at `check.rs:216,249,971,1110` and `expr.rs:71`.
- Both release scale-suite commands exited 101 on `c0/k1` at N = 780 with `Fuel`. The [JN scale report](../../crates/k1-bench/SCALE_REPORT.md) gives the individual worker results. The IN → IZ figures in §3C are historical.
