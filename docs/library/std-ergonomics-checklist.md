# Standard Library Ergonomics, Workarounds & Small-Kernel Checklist

Status: **Active** (successor to the completed [std-api-cleanup-plan.md](std-api-cleanup-plan.md), landed through `eacf50f`; Track 1A, non-`facts.rs` Track 1B, and all of Track 3 landed on `std-ergonomics-wave1` through `88741a1`).
Priority tracks (per Minus, 2026-12-29): **Track 1 (tagged `lib/std/` elaborator/tactic workarounds)** and **Track 3 (Rule U top-offenders implicit burn-down)** first, followed by **Track 2 (`test theorem` sweep)** and **Track 4 (small-kernel `unfinished/std.txt` cliffs)**.
Guardrails: fix root causes in `crates/` rather than adding library hacks; keep `scripts/test` and `heather fmt --check lib` green at every commit; update the `front_door.rs` Rule U ratchet as caps drop.

---

## Track 1 — Burn Down Tagged `// workaround:` Sites in `lib/std/` (Priority)

Every item below had live callers in `lib/std/` marked with `// workaround:` (21 sites at baseline; **18 sites retired**, only the 3 `omega`/`facts.rs` sites remain, intentionally deferred until after the parallel perf session).

### 1A. Elaborator / Notation / Unification Workarounds — **Complete (8 / 8)**
- [x] **`[[set-literal-as-first-argument]]`** (`e79f411`, closed; 7 files simplified back to `[x]`, regression tests added).
- [x] **`[[power-on-nat-leaves-a-universe]]`** (`491e2bc`, closed; 2 files simplified to `2 ^ k`, regression tests added).
- [x] **`[[instance-chosen-before-its-type]]`** (`1f664ed`, closed; `rounded_series.hthr` simplified, regression tests added).
- [x] **`[[compare-at-a-known-type]]`** (`1f664ed`, closed; `table.hthr` simplified, regression tests added).
- [x] **`[[match-computes-the-goal-too-far]]`** (`44056ef`, `be69d3e`, closed; `power.hthr` simplified, `is_declared_relation` guard added so non-relation predicates still unfold cleanly).
- [x] **`[[refl-before-a-default-proof-is-found]]`** (`44056ef`, closed; `matrix.hthr` simplified, regression tests added).
- [x] **`[[equation-of-a-function-with-proof-arguments]]`** (`f45efc5`, closed; `moving.hthr` comment removed, `decreases` Fuel/Depth tactic-view fallback + identity `J` skip + `decreases_equation_with_proof_arguments` test added).
- [x] **Elaborator `Eq::trans` flipped-meta fast path** (`be69d3e`; `calc.rs::crossed`/`half_crossed` + `retry.rs` fast defer + `turned.hthr` `theorem first` regression).

### 1B. Tactic Workarounds (`omega`, `rw`, `linarith`) — **3 / 6 Done; 3 `omega` (`facts.rs`) Deferred**
- [x] **`[[by-rw-refuses-an-open-universe]]`** (`491e2bc`, closed; `hash_map.hthr:415` simplified, regression tests added).
- [ ] **`[[omega-five-subtractions]]`** (1 file: `lib/std/text/lines.hthr:381`) — *deferred until after parallel perf session (`crates/elab-v2-arena/src/tactics/facts.rs` boundary)*.
- [ ] **`[[omega-takes-the-general-rule-first]]`** (1 file: `lib/std/data/bitvec/natural.hthr:53`) — *deferred until after parallel perf session (`facts.rs` boundary)*.
- [ ] **`[[omega-closes-arbitrary-goal-by-contradiction]]`** (1 file: `lib/std/cost/native/claim.hthr:398`) — *deferred until after parallel perf session (`facts.rs` boundary)*.
- [x] **`[[linarith-inverse-proofs]]`** (`be69d3e`, closed; `tactics/relation.rs` + `tactics/ordered.rs` inverse aliasing, `log.hthr` simplified to `by linarith(sub_le(...))`, `division.hthr` regression tests added).
- [x] **Verify/retire closed `[[omega-large-literals]]` sites** (`be69d3e`; `lib/std/number/words.hthr:281,306` now close directly via `by omega`).

---

## Track 2 — Expand `test theorem` Across `lib/std/` Example & Smoke Modules

Pilot in Wave 5 converted 70 inline examples across 23 modules. Remaining unimported inline example/smoke suites to audit and convert to `test theorem` (privatizing example-only helper `fn`s and tidying `unfinished/std.txt`):

- [ ] `lib/std/graph/examples.hthr` (25 computation examples currently in `unfinished/std.txt`).
- [ ] `lib/std/memory/heap/examples.hthr` (12 examples in `unfinished/std.txt`) and `lib/std/memory/examples/*.hthr` (~10 examples).
- [ ] `lib/std/data/smoke.hthr`, `lib/std/num/smoke.hthr`, `lib/std/tactic/base_smoke.hthr`, `lib/std/tactic/engines_smoke.hthr`.
- [ ] `lib/std/linear/solve.hthr` (`hilbert_answer`, `parallel_answer`, `textbook_answer`) and `lib/std/crypto/{aes,gcm}.hthr` standard test vectors (verify nothing imports them first).

---

## Track 3 — Rule U (`no_new_inferable_explicit_params`) Burn-Down — **Complete (534 → 0 Hits!)**

Burned down the entire `LEGACY` table in `crates/k1-cli/tests/front_door.rs` from **534 hits across 131 files** to **`const LEGACY: &[(&str, usize)] = &[];` (0 hits across all of `lib/std`)** in four verified waves:
- Wave 1 (`98d91fd`): `534 → 230` (`std/float`, `std/sys/machine`, `std/memory`, `std/data`, `std/codata`, etc.).
- Wave 2 (`93c349e`): `230 → 97` (`std/data/bitvec`, `uf`/`array`/`lanes`/`map`, `cost`/`crypto`/`misc`, `bytes` + non-loop `std/core`).
- Wave 3 (`a33884d`): `97 → 22` (`std/data/list/*`, `std/num/*` including `nat.hthr`, `int`, `rat`, `creal`).
- Wave 4 (`88741a1`): `22 → 0` (`std/core/{loop,range,source}.hthr` + `known_call_named` in `condition.rs`/`loops.rs` so `{ l }` stays implicit without beta-reducing the loop placeholder).

### 3A. Highest-Value User-Facing Core / Data Files
- [x] `lib/std/num/nat.hthr` and `lib/std/num/*` (`a33884d`).
- [x] `lib/std/core/loop.hthr`, `lib/std/core/range.hthr`, `lib/std/core/source.hthr` (`88741a1`), and `lib/std/core/{bool,option,fintype_card,when}.hthr` (`93c349e`).
- [x] `lib/std/data/bitvec/{div,facts,bounds,sint,nat}.hthr` (`93c349e`).
- [x] `lib/std/data/list/{list,annotate,words}.hthr` (`a33884d`) + `lib/std/data/vec/ring_buffer.hthr` (`98d91fd`).
- [x] `lib/std/data/hash/swiss/{ctrl,model,probe}.hthr` (`98d91fd`) + `lib/std/data/uf/union_find.hthr` (`93c349e`) + `lib/std/data/tree/seg_tree.hthr` (`98d91fd`).

### 3B. Float, Memory, Crypto & Sys Heavy-Hitters
- [x] `lib/std/float/*` (`98d91fd`).
- [x] `lib/std/memory/*` (`98d91fd`).
- [x] `lib/std/sys/machine/*` (`98d91fd`).
- [x] `lib/std/crypto/*` (`93c349e`).

---

## Track 4 — Next Small-Kernel Cliffs (`459` Remaining in `unfinished/std.txt`)

After linear `BitVec::digit`/`to_nat` retired 195 entries (`654 → 459`), remaining clusters by area are `std::memory` (141), `std::text` (69), `std::world` (58), `std::number` (51), `std::tactic` (43), `std::crypto` (37), `std::graph` (27), `std::data` (23), `std::linear` (8), `std::parse` (2).

- [ ] `[[proofs-in-definitions-as-theorems]]`: eliminate proof-field duplication in `std::data::lanes`, `std::crypto::sha2_{lanes,schedule}`, and `std::linear` loops.
- [ ] `[[small-kernel-repeats-shared-terms]]`: address repeated shared terms in `std::world` (58 entries).
- [ ] `[[small-kernel-evaluates-calls-before-it-compares-them]]`: address eager call evaluation in `std::memory` (141 entries).
- [ ] `[[small-kernel-opens-structures-first]]`: audit remaining `std::number` `Mod(n)` / `ring` and `std::data` structure proofs.
