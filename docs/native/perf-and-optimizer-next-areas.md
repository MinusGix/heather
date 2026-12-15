# Performance Modeling & Verified Optimization: Next Areas

Last updated: **2026-12-15**. Complements (and does not duplicate)
[`optimizer-design.md`](optimizer-design.md) (plan-replayer architecture & pass
interfaces), [`performance-models-design.md`](performance-models-design.md)
(layered model design & Rung 1–4C history), and
[`performance-modeling-showcase.md`](performance-modeling-showcase.md) (Zen 3
field report & live tooling examples).

Each area below tracks what landed in the **Waves 1–2 push** (78/78 linked
kernels certified with zero-axiom `EndToEnd` proofs, `101,498 → 100,661 B` with
39 of 41 changed kernels shrinking up to `-27.7%` on top of Rung 4A/4B) and the
remaining frontier grounded in `M_full(θ)`, `--explain-optimizer=all`,
`heather obj mine-rules`, and `heather obj superopt`.

---

## Priority Overview

| Area | Status (2026-12-15) | Remaining Frontier |
|---|---|---|
| **1. Model-guided codegen (Rung 4C)** | **Tier 1A landed:** plan-controlled `MCorePolicy::zen3()` seam in `bytes_level_plan.hthr` (arrival-time `LEA` vs `SHL+ADD`, plan-gated `CMOV`, smarter `spill_victim_score`) | **Tier 1B (`--tune` / PGO):** trace-driven `M_full(θ)` tuning for prefetch lookahead, unroll factor, and branch entropy; extend `PREFETCHT0` to `StaticBTree` / hash groups; `M_core`-scored leaf scheduling |
| **2. Close the "blocked by missing proof" loop** | **Landed:** general inductive `HeaderFact` (`HRel` in `bytes_level_rels.hthr`: `ScaleLe`/`AtMost`, bitmask & conditional wrap-around, monotone steps) + 9 rules (`rh_get_or` `-27.4%`, `336 → 244 B`) + `heather obj mine-rules` (`--explain-optimizer=json` → 3-bucket classifier + `superopt`) | Prove & propagate `empty_count > 0` in `swiss_flat_*` to drop outer `steps < num_groups` guard; expand `mine-rules` corpus sweeps |
| **3. Structural loop & CFG passes** | **Landed:** `Move<W>` / `Stage` / `RoutineStage` combinators (`bytes_level_move.hthr`), generic `Hoist(expr)` LICM with static `ids_below` proof, verified `Unroll(k)` / `Peel(k)` (`bytes_level_unroll.hthr`), `SharedExit` tail dedup, alpha-shared loop tails (`ThreadedPass`), extended `CMOVcc` (`stree_lower_bound` `-27.7%`, `eytzinger_lower_bound` `-21.5%`, `ring_push` `-21.4%`) | `Carry` loop-induction strength reduction (`M_core`-gated); whole-program `InlineWithFacts` call-site routing (`levenshtein::scan`, hot solver helpers) |
| **4. x86-64 ISA & regalloc parity** | **Non-SIMD pack landed:** `AdcRR`/`SbbRR`/`AdcRI8` (`x86_64*` + shared `function_ir_lower.hthr` `cmp; adc`), 64-bit mem-op `WordCmp`/`IndexedWordCmp` (`bytes_level_lower.hthr` only) | Lift 8-word `parameter_registers()` ABI cap (`issues/bytes-level-parameter-abi-cap.md`), callee-saved register assignment in multi-slice kernels, **verified SSE2/AVX2 SIMD lane** (16-way SwissTable, 8-way `StaticBTree`) |
| **5. Model fidelity & Layer 1–2 / 1b proofs** | **Landed:** `M_full` SW-prefetch vs. demand `L1D` miss separation + 64B cache-line split modeling; zero-axiom cache-line/LRU proofs for `StaticBTree`, `FenwickTree`, `RobinHoodMap`, `SwissTable` (`ds_cache_proofs.hthr`); zero-axiom IR + x86-64 CT/branchless certifiers (`bytes_level_ct.hthr`, `x86_64_ct.hthr`) | Multi-CPU `heather obj fit` + `sim --validate` calibration on Zen 4, Intel Golden Cove / Sapphire Rapids; µop-cache / fetch-alignment modeling |
| **6. Single-IR cutover & cert scale** | **Landed:** O(N) chained cert staging (`crates/cli/src/owned/staged.rs` + per-round `post_chains`: `cc_solve` cert `-3.99×` / RSS `-6.04×` to `1.16 GiB`, `cutsat_solve` cert `-4.20×`); all 5 remaining `translated_runs_as_old` + `program_fits` forms closed (zero axioms, **17/17** `EXPORTS.tsv` fit) | Switch `EXPORTS.tsv` (`compile-x86`) over to `bytes_level` and delete legacy `FunctionIR` buffer lowering; retire `bytes_level`'s multi-width `Valuation()` (`issues/bytes-level-single-width-locals.md`) |

---

## 1. Closing the Loop: `M_core` / `M_full`-Guided Selection & Scheduling

Split model-guided codegen cleanly into two tiers:
- **Tier 1A (always-on, static `M_core` seam):** Make choice-bearing lowerings
  and passes plan-controlled (`Place` / plan flags instead of hardcoded
  thresholds) and score 2–4 candidates in the untrusted planner using static
  arrival-time / port-pressure / branch-vs-`CMOV` rules seeded from
  `profiles/llvm/*.json`. Microsecond compile cost, zero extra proof work.
- **Tier 1B (opt-in `--tune` / PGO, trace-driven `M_full`):** Use `M_full(θ)`
  over representative working sets for dataset-dependent knobs (prefetch
  lookahead distance, unroll factor, low-entropy vs high-entropy branches).

Today the performance models observe and validate the compiler's output, but the
untrusted searchers (`bytes_level_search.hthr`, `bytes_level_plan.hthr`,
`function_ir_lower.hthr`) still make local heuristic decisions (instruction count
or simple register-pressure counts).

- **Late-operand-aware `LEA` vs `SHL+ADD` selection:** As documented in
  [`performance-modeling-showcase.md` §3](performance-modeling-showcase.md#3-case-study-1-the-11-cycle-late-operand-lea-discovery),
  unconditionally folding `2 * r8 + r10` into Zen 3's 2-cycle complex
  `lea r8, [r10 + r8*2]` wins at L1/L2 (`+5–6%`) but costs `+11.1 cyc/call` at
  L3 because `r10` arrives late off the load-compare-`setb` chain while `r8` is
  already ready. Scoring candidate lowerings with arrival-time-aware `M_core`
  (tracking load-dependent operands) makes this decision principled instead of
  hardcoded.
- **Cost-guided `CMOV` vs branch selection:** `bytes_level_cmov.hthr` and
  `bytes_level_branchless.hthr` currently apply structurally. Wiring the
  branch-vs-`CMOV` crossover inequality (already proved in `x86_64_cost.hthr`
  and `speculative_mlp_proofs.hthr`) lets highly predictable error/bounds arms
  stay as cheap predicted branches while unpredictable data compares become
  `setcc`/`cmovcc`.
- **`M_core`-scored leaf scheduling & rewrite extraction:** Replace pure
  instruction-count / register-pressure tie-breaking in
  `bytes_level_search.hthr` and leaf scheduling (`optimizer-design.md` §12) with
  `M_core(cpu)` critical-path + port-pressure scoring.
- **Model-tuned software prefetching:** Use `M_full` sweeps over L2/L3 sizes to
  select prefetch lookahead distance (`4*i` vs `8*i` vs `16*i`) and extend
  verified `PREFETCHT0` beyond binary trees (`eytzinger`) to 9-ary `StaticBTree`
  (`stree_lower_bound`) child blocks and next-probe hash groups (`swiss`, `rh`).

---

## 2. Closing the "Blocked by Missing Proof" Loop

`--explain-optimizer=all` now gives us a ranked hit list of exactly which
missing proofs cost the most cycles inside hot loops.

- **Robin Hood (`rh_get_or`, `rh_insert`, `rh_remove`):** `--explain-optimizer=all`
  flags three hot-loop bounds checks at ~60 est. cycles each: `meta[slot]`,
  `kv[2*slot]`, and `kv[2*slot + 1]`. Eliminating them needs:
  1. Carrying the wrap-around induction invariant `slot < cap` across both
     `slot = (slot + 1) & mask` and conditional wrap
     `if slot + 1 == cap { 0 } else { slot + 1 }` in `HeaderFact`.
  2. Relating `kv.len() = 2 * cap` (`cap <= kv.len() >> 1`) so
     `shl_below_of_lt_shr` and `shl_add_below_of_lt_shr` fire automatically.
- **SwissTable (`swiss_flat_*`):** Prove and carry the `empty_count > 0`
  invariant to drop the outer `steps < num_groups` termination guard on probe
  loops, and propagate `g < ng` + `slot < 8 * ng` to discharge inner `kv`
  indexing checks.
- **Auto-mining `--explain-optimizer=json` into `heather obj superopt`:** Build
  a small driver (a proposed `mine-rules` subcommand or a flag on `superopt`) that reads
  `blocked_opportunities` from `heather.perf.explain.v1` JSON, normalizes each
  hot expression / failed rule leaf, runs `heather obj superopt --abduce --verify`
  under a budget, and prints ready-to-paste zero-axiom `rule theorem` candidates
  for `function_ir_rules.hthr` (filtering out rules already subsumed by existing
  ones).

---

## 3. Structural Loop & CFG Optimizations

Building directly on the pass vocabulary in
[`optimizer-design.md` §12](optimizer-design.md) (`Hoist`, `Carry`, `Unroll`,
`InlineWithFacts`):

- **General invariant-expression LICM:** `bytes_level_licm.hthr` currently
  hoists 64-bit constants outside signed-32-bit range out of loops with
  `ps.len() <= 11`. Generalize to pure loop-invariant word computations
  (`cap - 1`, `kv_len >> 1`, shifted masks, invariant `Offset` bases) gated by
  register pressure so hoisting never introduces spills.
- **Shared exit arms / jump threading:** Even tight kernels like
  `eytzinger_lower_bound` still emit repeated exit trampolines
  (`xor rax, rax; jmp +3; xor rax, rax; ret; xor rax, rax; ret`, 13 redundant
  bytes in `BB9..BB13`). Deduplicating identical return tails and threading
  empty `jmp`-to-`jmp` blocks in structured lowering shrinks almost every one of
  the 59 linked kernels with zero runtime downside.
- **Fixed-trip small-loop unrolling (`Unroll(k)`):** Particularly high payoff
  for `stree_lower_bound`'s 8-element inner node scan (eliminating loop counter
  and branch overhead completely inside a single 64B cache line), plus `crc32`,
  `memchr8`, and `sha256_compress`.
- **Loop-induction strength reduction (`Carry`):** Maintain `j = 8 * i` or
  stepped pointers across `Again` only when `M_core` prefers it over x86 scaled
  SIB addressing (`[base + idx*8]`).
- **Call-site specialization (`InlineWithFacts`):** Wire whole-program routing
  for specialized copies (e.g., `levenshtein::scan` called from `distance` with
  `table.len() >= 256`, and small hot helpers in `cutsat_solve` / `cc_solve`).

---

## 4. x86-64 ISA & Register-Allocation Frontier

Comparing Heather `.o`s side-by-side against `gcc -O3 -march=znver3` highlights
four concrete ISA/ABI levers where GCC still has an architectural edge (see the
[shared vs. legacy lowering table](optimizer-design.md) — pure word/flag ops go
once in shared `function_ir_lower.hthr`, memory-operand ALU goes in
`bytes_level_lower.hthr` only, with zero double work in legacy buffer lowering):

- **`ADC` / `SBB` (carry-flag arithmetic):** Turns `eytzinger`'s 4-instruction
  branchless update (`cmp; mov 0; setb; shl+add/lea`, 4–5 cycles) into **2
  instructions (`cmp r10, rdx; adc r8, r8`)** — 1 cycle from `cmp` to `r8`,
  eliminating both the zeroing `mov` and the late-operand `LEA` penalty at once!
  Also unlocks clean multi-limb arithmetic (`lex_numeral`, bignums).
- **64-bit memory-operand ALU & word/dword `MOVZX`/`MOVSX`:** Allowing
  `cmp QWORD PTR [rdi + r8*8], rdx` (instead of `mov r10, [rdi + r8*8]; cmp r10, rdx`)
  fuses the load and compare into a single micro-fused instruction and frees a
  scratch register inside `eytzinger`, `stree`, `swiss`, and `rh`.
- **Register pressure & the 8-word parameter ABI cap:** Lifting the 8-word
  `parameter_registers()` cap (`issues/bytes-level-parameter-abi-cap.md`) and
  improving callee-saved register assignment around multi-slice routines
  (`swiss_flat_insert`, `rh_insert`, `cutsat_solve`, `cc_solve`) cuts stack
  spills in the heaviest kernels.
- **Verified SIMD lane (SSE2 / AVX2):** Adding a compact verified subset
  (`movdqu`, `pcmpeqb`, `pcmpgtq`, `pmovmskb`, `vpbroadcastb`) unlocks true
  16-way SwissTable control-byte probing (2× group width in 3 instructions) and
  8-key single-cache-line SIMD comparison for `stree_lower_bound` (replacing the
  8-iteration scalar inner loop with 2–3 vector compares + `pmovmskb` + `tzcnt`).

---

## 5. Model Fidelity, Multi-CPU Calibration & Formal Performance Proofs

- **Closing `M_full` residuals:**
  - Separate **software-prefetch fills** from **demand L1D misses** in `M_full`
    counter reporting (currently `eytzinger:524287` reports `0.01` simulated
    demand `L1D_miss` while Linux `L1-dcache-load-misses` counts the `9.25`
    lines brought in via `prefetcht0`).
  - Model 64B cache-line split loads and instruction fetch/µop-cache alignment
    effects (explaining small 1–3 cycle swings on hot L1 kernels like `rh:1024`).
  - Run `heather obj fit` + `heather obj sim --validate` on additional silicon
    (Zen 4, Intel Alder Lake / Golden Cove, Sapphire Rapids) to verify cross-vendor
    portability of the LLVM-prior + delta-fit workflow.
- **Climbing the Layer 1 / Layer 2 formal proof ladder (zero axioms):**
  - `FenwickTree`: prove `add` and `prefix_sum` touch `≤ popcount(i)` / `≤ log2(n)`
    elements and bound distinct cache lines.
  - `RobinHoodMap`: prove contiguous linear probe spans of length `k` touch
    `≤ ⌈(k * elem_bytes) / 64⌉ + 1` cache lines.
  - `StaticBTree` (`stree_lower_bound`): prove each 8-key 64B-aligned node
    resides in **exactly 1 cache line**, bounding a `d`-level traversal to
    `≤ d = ⌈log_9 N⌉` cache lines (strictly dominating binary search and
    Eytzinger at large `N`).
  - `SwissTable`: prove first-group hits touch `≤ 1` control cache line + `1`
    key/value line.
- **Layer 1b — Constant-time taint & assembly property certifiers:** Reuse
  `perf_trace.hthr`'s `TraceEvent` stream (`Branch(taken)` + `Load(addr)` +
  `Store(addr)` + variable-time `UDiv`/`URem`) to build both a proved-sound
  `bytes_level` public/secret taint checker (`ct_check`) and reusable x86-64
  emitted-assembly certifiers (`asm_branchless`, `asm_no_var_time`,
  `asm_ct_taint`) so any kernel can be certified branchless and/or
  secret-independent by `refl` with zero axioms.

---

## 6. Single-IR Convergence & Certification Scale

- **Finish `translated_runs_as_old` (`issues/bytes-level-translation.md`):**
  Retire `FunctionIR`'s separate lowering so `sha256_*`, `sha512_*`, and
  `scan_token*` (`EXPORTS.tsv`) automatically inherit all `bytes_level` passes
  (`HeaderFact`, LICM, `CMOV`, `branchless`, `prefetch`, register coalescing)
  without maintaining two optimizers.
- **Single-width `bytes_level` locals (`issues/bytes-level-single-width-locals.md`):**
  Retire the inherited multi-width `Valuation()` wart after cutover to simplify
  replay proofs and lower kernel term sizes.
- **Replay certificate memory headroom:** Today 4-way parallel `./scripts/linked`
  can exceed the 8 GiB virtual-memory rail on `cc_solve` / `cutsat_solve` unless
  capped with `HEATHER_KERNEL_WORKERS=1`. Root causes in
  `crates/cli/src/owned/staged.rs` include quadratic full-suffix `Place`
  literals (`{p}_pl_{len}` and `{p}_rest_{k}`) and re-evaluating
  `owned_rules()`, `({plan}).live`, and `({plan}).leaves.drop(pos)` inside every
  staged `BodyLeaves` theorem. Chaining placement/leaf suffixes and sharing
  hoisted definitions restores fast full-parallel regeneration across all 78+
  kernels.
