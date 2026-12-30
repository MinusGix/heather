# Standard Library Ergonomics, Workarounds & Small-Kernel Checklist

Status: **Active** (successor to the completed [std-api-cleanup-plan.md](std-api-cleanup-plan.md), landed through `eacf50f`).
Priority tracks (per Minus, 2026-12-29): **Track 1 (tagged `lib/std/` elaborator/tactic workarounds)** and **Track 3 (Rule U top-offenders implicit burn-down)** first, followed by **Track 2 (`test theorem` sweep)** and **Track 4 (small-kernel `unfinished/std.txt` cliffs)**.
Guardrails: fix root causes in `crates/` rather than adding library hacks; keep `scripts/test` and `heather fmt --check lib` green at every commit; update the `front_door.rs` Rule U ratchet as caps drop.

---

## Track 1 — Burn Down Tagged `// workaround:` Sites in `lib/std/` (Priority)

Every item below has live callers in `lib/std/` marked with `// workaround:` that can be simplified as soon as the elaborator/tactic root cause is fixed.

### 1A. Elaborator / Notation / Unification Workarounds
- [ ] **`[[set-literal-as-first-argument]]`** (7 files: `lib/std/finite/{counting,product,set,sum}.hthr`, `lib/std/graph/{examples,reach,shortest}.hthr`): fix solver crash (`solve.rs`) when a set literal `[x]` is the first argument of a call before its element type is known; simplify `FinSet::of([x])` back to `[x]`.
- [ ] **`[[power-on-nat-leaves-a-universe]]`** (2 files: `lib/std/analysis/functions/{approx,approx/log}.hthr`): stop `2 ^ k` on `ℕ` from leaving an unsolved universe when ring classes are in scope; remove explicit instance workarounds.
- [ ] **`[[instance-chosen-before-its-type]]`** (1 file: `lib/std/analysis/functions/rounded_series.hthr:103`): allow implicit instance resolution to wait until call-site types are solved (e.g. `bounded(same_refl(_))` at `Rat`).
- [ ] **`[[compare-at-a-known-type]]`** (1 file: `lib/std/memory/table.hthr:36`): fix `<P: Compare>` calls at `ℕ` (fuel exhaustion) and `Pair<ℕ, K>` (silent type mismatch) so callers do not have to annotate `P` explicitly.
- [ ] **`[[match-computes-the-goal-too-far]]`** (1 file: `lib/std/linear/power.hthr:17`): keep `match k` from unfolding `≈` in the goal past substitution of `k` (matching `if` behavior) so `rw`/`calc` work directly inside `match` arms on matrices/rationals.
- [ ] **`[[refl-before-a-default-proof-is-found]]`** (1 file: `lib/std/linear/matrix.hthr:541`): solve default proof arguments in the statement before checking `Refl()` on functions with `decreases`.
- [ ] **`[[equation-of-a-function-with-proof-arguments]]`** (1 file: `lib/std/memory/moving.hthr`): fix generated `*_eq` proof fuel blowup for `decreases` functions carrying proof arguments.
- [ ] **Elaborator `Eq::trans` flipped-meta fast path** (`crates/elab-v2-arena/src/tactics/calc.rs::crossed`): catch flipped `Eq::trans` arguments when one side is still an unsolved metavariable (`from: a = b`, `to: b = ?m`) so `fits_goal` flips without eagerly unfolding `a` (noticed on `Quads.hthr:91` and `wide.hthr:139`).

### 1B. Tactic Workarounds (`omega`, `rw`, `linarith`)
- [ ] **`[[by-rw-refuses-an-open-universe]]`** (1 file: `lib/std/memory/hash_map.hthr:415`): allow `by rw(…)` to accept proofs when a goal type still has an open universe variable.
- [ ] **`[[omega-five-subtractions]]`** (1 file: `lib/std/text/lines.hthr:381`): lift/fix the 4-subtraction cliff in `omega` (and give a real resource/limit message rather than "not arithmetic"); remove named-difference workarounds in `lines.hthr`.
- [ ] **`[[omega-takes-the-general-rule-first]]`** (1 file: `lib/std/data/bitvec/natural.hthr:53`): prefer more specific `register omega` rules (e.g. `u64.Fits(n)`) over general class rules (`N.Fits(n)`) so concrete word bounds stay `2 ^ 64` instead of unfolding `u64.limit`.
- [ ] **`[[omega-closes-arbitrary-goal-by-contradiction]]`** (1 file: `lib/std/cost/native/claim.hthr:398`): let `omega` close arbitrary goals when linear arithmetic hypotheses are contradictory (and audit remaining `false_elim(by omega)` sites).
- [ ] **`[[linarith-inverse-proofs]]`** (1 file: `lib/std/analysis/functions/log.hthr:124`): treat `K.inv(x, p)` with different non-zero proofs `p` as the same unknown in `linarith` (matching `ring`).
- [ ] **Verify/retire closed `[[omega-large-literals]]` sites** (2 lines in `lib/std/number/words.hthr:281,306`): issue is already closed; check if `by omega` now closes both `room` obligations directly and drop the stale comments.

---

## Track 2 — Expand `test theorem` Across `lib/std/` Example & Smoke Modules

Pilot in Wave 5 converted 70 inline examples across 23 modules. Remaining unimported inline example/smoke suites to audit and convert to `test theorem` (privatizing example-only helper `fn`s and tidying `unfinished/std.txt`):

- [ ] `lib/std/graph/examples.hthr` (25 computation examples currently in `unfinished/std.txt`).
- [ ] `lib/std/memory/heap/examples.hthr` (12 examples in `unfinished/std.txt`) and `lib/std/memory/examples/*.hthr` (~10 examples).
- [ ] `lib/std/data/smoke.hthr`, `lib/std/num/smoke.hthr`, `lib/std/tactic/base_smoke.hthr`, `lib/std/tactic/engines_smoke.hthr`.
- [ ] `lib/std/linear/solve.hthr` (`hilbert_answer`, `parallel_answer`, `textbook_answer`) and `lib/std/crypto/{aes,gcm}.hthr` standard test vectors (verify nothing imports them first).

---

## Track 3 — Rule U (`no_new_inferable_explicit_params`) Top-Offenders Burn-Down (Priority)

Current ratchet lives in `crates/k1-cli/tests/front_door.rs:825-958` (~350 total across 132 files, heavily concentrated in the top ~12 files). Every pass shrinks the `LEGACY` cap in `front_door.rs` in the same commit.

### 3A. Highest-Value User-Facing Core / Data Files
- [ ] `lib/std/num/nat.hthr` (**37** hits) — highest caller payoff; run as a dedicated focused pass.
- [ ] `lib/std/core/loop.hthr` (**16** hits) + `lib/std/core/{bool,option,range,fintype_card,when}.hthr` (**23** combined).
- [ ] `lib/std/data/bitvec/{div,facts,bounds,sint,nat}.hthr` (**34** combined; `div.hthr` alone has 15).
- [ ] `lib/std/data/list/list.hthr` (**13** hits) + `lib/std/data/vec/ring_buffer.hthr` (**17** hits).
- [ ] `lib/std/data/hash/swiss/{ctrl,model,probe}.hthr` (**17** combined) + `lib/std/data/uf/union_find.hthr` (**9**) + `lib/std/data/tree/seg_tree.hthr` (**6**).

### 3B. Float, Memory, Crypto & Sys Heavy-Hitters
- [ ] `lib/std/float/{eft,p3109/codes,round/at,float,project,round/real,elementary/trig_law,round/core,dyadic}.hthr` (**123** combined — `eft.hthr` 42, `p3109/codes.hthr` 30, `round/at.hthr` 12).
- [ ] `lib/std/memory/heap/{blocks,table,bits,right,needs}.hthr` (**37** combined; `blocks.hthr` 13, `table.hthr` 10).
- [ ] `lib/std/sys/machine/{list_path,memory,array_path,part,footprint_frame,access_frame,stored}.hthr` (**37** combined).
- [ ] `lib/std/crypto/{sha2,sha2_stream}.hthr` (**15** combined).

---

## Track 4 — Next Small-Kernel Cliffs (`459` Remaining in `unfinished/std.txt`)

After linear `BitVec::digit`/`to_nat` retired 195 entries (`654 → 459`), remaining clusters by area are `std::memory` (141), `std::text` (69), `std::world` (58), `std::number` (51), `std::tactic` (43), `std::crypto` (37), `std::graph` (27), `std::data` (23), `std::linear` (8), `std::parse` (2).

- [ ] `[[proofs-in-definitions-as-theorems]]`: eliminate proof-field duplication in `std::data::lanes`, `std::crypto::sha2_{lanes,schedule}`, and `std::linear` loops.
- [ ] `[[small-kernel-repeats-shared-terms]]`: address repeated shared terms in `std::world` (58 entries).
- [ ] `[[small-kernel-evaluates-calls-before-it-compares-them]]`: address eager call evaluation in `std::memory` (141 entries).
- [ ] `[[small-kernel-opens-structures-first]]`: audit remaining `std::number` `Mod(n)` / `ring` and `std::data` structure proofs.
