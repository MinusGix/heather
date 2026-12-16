# Performance Modeling & Verified Optimization: Next Areas

Last updated: **2026-12-16**. Complements (and does not duplicate)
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

| Area | Status (2026-12-16) | Remaining Frontier |
|---|---|---|
| **1. Model-guided codegen (Rung 4C)** | **Tier 1A landed:** plan-controlled `MCorePolicy::zen3()` seam in `bytes_level_plan.hthr` (arrival-time `LEA` vs `SHL+ADD`, plan-gated `CMOV`, smarter `spill_victim_score`) | **Tier 1B (`--tune` / PGO):** trace-driven `M_full(θ)` tuning for prefetch lookahead, unroll factor, and branch entropy; extend `PREFETCHT0` to `StaticBTree` / hash groups; `M_core`-scored leaf scheduling |
| **2. Close the "blocked by missing proof" loop** | **Landed:** general inductive `HeaderFact` (`HRel` in `bytes_level_replay.hthr` with `Rel` from `bytes_level_rels.hthr`: `ScaleLe`/`AtMost`, bitmask & conditional wrap-around, monotone steps) + 9 rules (`rh_get_or` `-27.4%`, `336 → 244 B`) + `heather obj mine-rules` (`--explain-optimizer=json` → 3-bucket classifier + `superopt`) | Prove & propagate `empty_count > 0` in `swiss_flat_*` to drop outer `steps < num_groups` guard; expand `mine-rules` corpus sweeps |
| **3. Structural loop & CFG passes** | **Landed:** `Move<W>` / `Stage` / `RoutineStage` combinators (`bytes_level_move.hthr`), generic `Hoist(expr)` LICM with static `ids_below` proof, verified `Unroll(k)` / `Peel(k)` (`bytes_level_unroll.hthr`), `SharedExit` tail dedup, alpha-shared loop tails (`ThreadedPass`), extended `CMOVcc` (`stree_lower_bound` `-27.7%`, `eytzinger_lower_bound` `-21.5%`, `ring_push` `-21.4%`) | `Carry` loop-induction strength reduction (`M_core`-gated); whole-program `InlineWithFacts` call-site routing (`levenshtein::scan`, hot solver helpers) |
| **4. x86-64 instructions and register allocation** | **Non-SIMD pack landed:** `AdcRR`/`SbbRR`/`AdcRI8` (`x86_64*` + shared `function_ir_lower.hthr` `cmp; adc`), 64-bit mem-op `WordCmp`/`IndexedWordCmp` (`bytes_level_lower.hthr` only) | Measure stack argument and spill pressure after the [wider ABI](../../issues/bytes-level-parameter-abi-cap.md), improve callee-saved register assignment in multi-slice kernels, explore the **verified SSE2/AVX2 SIMD lane** (16-way SwissTable, 8-way `StaticBTree`) |
| **5. Model fidelity & Layer 1–2 / 1b proofs** | **Landed:** `M_full` SW-prefetch vs. demand `L1D` miss separation + 64B cache-line split modeling; zero-axiom cache-line/LRU proofs for `StaticBTree`, `FenwickTree`, `RobinHoodMap`, `SwissTable` (`ds_cache_proofs.hthr`); zero-axiom IR + x86-64 CT/branchless certifiers (`bytes_level_ct.hthr`, `x86_64_ct.hthr`) | Multi-CPU `heather obj fit` + `sim --validate` calibration on Zen 4, Intel Golden Cove / Sapphire Rapids; µop-cache / fetch-alignment modeling |
| **6. Single-IR cutover & cert scale** | **Landed:** O(N) chained cert staging (`crates/cli/src/owned/staged.rs` + per-round `post_chains`: `cc_solve` cert `-3.99×` / RSS `-6.04×` to `1.16 GiB`, `cutsat_solve` cert `-4.20×`); all 5 remaining `translated_runs_as_old` + `program_fits` forms closed (zero axioms, **17/17** `EXPORTS.tsv` fit) | [Shared lowering and scalar execution](architecture.md) are in production. Determine which rewrites to share across the [two optimizer routes](optimizer-design.md#current-optimizer-routes) and track certificate cost. |

---

## 1. Closing the Loop: `M_core` / `M_full`-Guided Selection & Scheduling

- **Static policy.** [`MCorePolicy::zen3`](../../lib/native/bytes_level/bytes_level_plan.hthr)
  is the default in `Program::plan` and `Routine::plan`. It guides
  address folding, conditional moves and spill choices. The planner
  selects a candidate. Checked lowering still establishes its semantics.
- **Proposed profile-guided tuning.** Use `M_full(θ)`
  over representative working sets for dataset-dependent knobs (prefetch
  lookahead distance, unroll factor, low-entropy vs high-entropy branches).

The static heuristics are a starting point for the following experiments.

- **Late-operand-aware `LEA` vs `SHL+ADD` selection:** As documented in
  [`performance-modeling-showcase.md` §3](performance-modeling-showcase.md#3-case-study-1-the-11-cycle-late-operand-lea-discovery),
  unconditionally folding `2 * r8 + r10` into Zen 3's 2-cycle complex
  `lea r8, [r10 + r8*2]` wins at L1/L2 (`+5–6%`) but costs `+11.1 cyc/call` at
  L3 because `r10` arrives late off the load-compare-`setb` chain while `r8` is
  already ready. Scoring candidate lowerings with arrival-time-aware `M_core`
  (tracking load-dependent operands) makes this decision principled instead of
  hardcoded.
- **Conditional moves and branches.** `mcore_want_cmov` already considers
  arithmetic selects, pairs of moves and load-dependent comparisons.
  Compare this policy to measured branch predictability. The owned
  `branchless_rstage` separately rewrites a Boolean choice between one
  and zero into a resize.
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

For the owned path use `--explain-optimizer=all` to inspect missing facts.
For runtime spans the same flag describes FunctionIR replay. A missed
machine fold need not appear in either report.

- **Robin Hood.** The [loop relations](../../lib/native/bytes_level/bytes_level_rels.hthr)
  and [word rules](../../lib/native/function_ir/function_ir_rules.hthr)
  include wraparound and scaled bounds. Inspect the remaining checks
  for the specific table layout before adding another rule.
- **SwissTable (`swiss_flat_*`):** Prove and carry the `empty_count > 0`
  invariant to drop the outer `steps < num_groups` termination guard on probe
  loops, and propagate `g < ng` + `slot < 8 * ng` to discharge inner `kv`
  indexing checks.
- **Rule mining.** [`heather obj mine-rules`](../../crates/cli/src/perf_mine_rules.rs)
  consumes optimizer reports and can run the superoptimizer. Sweep a
  broader corpus and compare proposed rules with the library before
  adding them.

---

## 3. Structural Loop & CFG Optimizations

The [pass guide](optimizer-design.md#choosing-a-pass-interface) distinguishes
available combinators from the stages enabled by each driver.

- **Compound branches.** Generalize the existing comparison fold to
  control-only Boolean expressions. The [scanner guard](optimizer-design.md#worked-example-for-the-scanner-guard)
  gives an instruction profile, a repeated bounds test across a call and
  a separate width optimization. Keep the costs of these changes distinct.
- **Loop invariants.** [`choose_hoist_expr`](../../lib/native/bytes_level/bytes_level_licm.hthr)
  searches for pure invariant expressions under pressure and size limits.
  It falls back to large constants in some loops. Measure spill costs
  before widening these limits.
- **Shared exits.** [`shared_exit_branch`](../../lib/native/bytes_level/bytes_level_cmov.hthr)
  already handles selected shapes. Check the residual jumps after the
  planner's shared exit and loop-tail choices before extending threading.
- **Small loops.** The [owned pipeline](../../lib/lang/ownership/owned_plans.hthr)
  tries constant-trip elimination. Evaluate [factor selection and peeling](../../lib/native/bytes_level/bytes_level_unroll.hthr)
  separately for larger loops.
- **Loop-induction strength reduction (`Carry`):** Maintain `j = 8 * i` or
  stepped pointers across `Again` only when `M_core` prefers it over x86 scaled
  SIB addressing (`[base + idx*8]`).
- **Call-site specialization (`InlineWithFacts`):** Wire whole-program routing
  for specialized copies (e.g., `levenshtein::scan` called from `distance` with
  `table.len() >= 256`, and small hot helpers in `cutsat_solve` / `cc_solve`).

---

## 4. x86-64 ISA & Register-Allocation Frontier

- **Carry chains and memory compares.** [Shared word lowering](../../lib/native/function_ir/function_ir_lower.hthr)
  already supports carry operations. [Bytes-level emission](../../lib/native/bytes_level/bytes_level_lower.hthr)
  includes comparison with a memory operand. Check placement and
  instruction selection on the hot path before adding new patterns.
- **Register pressure.** [Incoming arguments](../../issues/bytes-level-parameter-abi-cap.md)
  beyond six registers use stack slots. Measure the competition between
  live incoming words, saves and spills in multi-slice kernels.
- **Verified SIMD lane (SSE2 / AVX2):** Adding a compact verified subset
  (`movdqu`, `pcmpeqb`, `pcmpgtq`, `pmovmskb`, `vpbroadcastb`) unlocks true
  16-way SwissTable control-byte probing (2× group width in 3 instructions) and
  8-key single-cache-line SIMD comparison for `stree_lower_bound` (replacing the
  8-iteration scalar inner loop with 2–3 vector compares + `pmovmskb` + `tzcnt`).

---

## 5. Model Fidelity, Multi-CPU Calibration & Formal Performance Proofs

- The [simulator tests](../../crates/cli/tests/perf_sim.rs) distinguish
  software-prefetch fills from demand misses and check split loads and
  stores across 64-byte cache lines. Compare instruction-fetch alignment
  and µop-cache effects separately. Validate with `heather obj fit` and
  `heather obj sim --validate` on additional CPUs.
- The [data-structure proofs](../../lib/native/perf/ds_cache_proofs.hthr)
  cover Fenwick index sequences, Robin Hood probe spans, aligned tree
  traversals and first-group SwissTable hits. Check the alignment and
  trace hypotheses when using these bounds for another layout.
- The [IR leakage checker](../../lib/native/perf/bytes_level_ct.hthr)
  and [assembly checks](../../lib/native/perf/x86_64_ct.hthr) address
  different representations. An optimization that introduces a conditional
  jump can preserve functional results while changing the branch trace.
  Recheck any claimed machine-level property on the emitted code.

---

## 6. Single-IR Convergence & Certification Scale

- **Shared backend.** [Translation](../../issues/bytes-level-translation.md)
  covers all linked runtime programs. Those programs inherit machine
  lowering choices. Running an owned optimization stage after translation
  would require connecting its refinement law to runtime completion and
  entry proofs. Start with an explicit candidate and retain the unmodified
  translation when the check fails.
- **Scalar locals.** [Resolution](../../lib/native/bytes_level/bytes_level_resolve.hthr)
  handles mixed-width operands in default execution. The compact
  [machine proof](../../lib/native/bytes_level/bytes_level_words_lower.hthr)
  still needs its width check. Track its coverage independently.
- **Certificate size.** The [owned driver](../../crates/cli/src/owned/staged.rs)
  already chains suffixes and post-replay rounds. Measure check time and
  memory for `cc_solve` and `cutsat_solve` when adding stages or extending
  the facts serialized by the planner.
