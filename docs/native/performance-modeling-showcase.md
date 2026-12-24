# White-Box Performance Modeling & Proof-Carrying Optimization: Field Report & Showcase

Last updated: **2026-12-14**. Companion design & planning docs:
[`performance-models-design.md`](performance-models-design.md) (layered model architecture),
[`optimizer-design.md`](optimizer-design.md) (plan-replayer architecture),
[`perf-and-optimizer-next-areas.md`](perf-and-optimizer-next-areas.md) (prioritized next frontiers), and
[`native-benchmarking.md`](../archive/native-benchmarking.md) (the harnesses of the compiler before K1).

---

## 1. Why build a white-box CPU model beside a proof-carrying compiler?

Conventional compilers (LLVM, GCC) guide optimization with hundreds of scattered heuristics—magic cost constants, opaque inline thresholds, and fixed pass pipelines—largely because maintaining both a detailed microarchitectural model and formal correctness machinery was historically too expensive.

Heather splits the problem along a strict trust boundary:

- **Soundness stays zero-axiom and completely independent of timing:** Every compiled `owned fn` emits a kernel-checked `EndToEnd` certificate over its actual x86-64 machine bytes (`--deny-axioms`). A wrong timing prediction can only cost speed, never correctness.
- **Performance prediction is explicit, calibrated, and white-box:** Instead of guessing why a kernel is slow, we run the exact emitted ELF64 `.o` bytes through a mechanistic microarchitectural simulator (`M_full(θ)` in `heather obj sim`), calibrate `θ` on local silicon (`heather obj fit`), validate against 5 Linux `perf_event_open` hardware counters (`--validate`), inspect exact per-instruction heatmaps (`heather obj perf --heatmap`), ask the optimizer which high-value transformations are *blocked by missing proofs* (`--explain-optimizer=all`), and synthesize guarded `by bv_decide()` rewrite certificates automatically (`heather obj superopt --abduce --verify`).

Every measurement below was taken on real **AMD Ryzen 7 5700X (Zen 3)** silicon against Heather's kernel-certified x86-64 binaries (`crates/linked/generated/*.s`), with zero `unsafe` Rust anywhere in the tooling and zero axioms in any certificate.

---

## 2. The Mechanistic Model (`M_full(θ)`) & Silicon Calibration

Rather than simulating circuit flip-flops, `M_full(θ)` (`crates/cli/src/perf_sim.rs`) composes six small, deterministic state machines over a concrete decoded x86-64 execution trace:

1. **Front-end & µop execution:** LLVM 20.1.0 scheduling priors (`profiles/llvm/{zen2,zen3,zen4,skylake,icelake,alderlake,sapphire_rapids}.json`, `Apache-2.0 WITH LLVM-exception`), zero-latency `xor r, r` idioms, `mov` elimination, `cmp`/`test` + `jcc` macro-fusion, and a 4096-cycle per-port `PortCalendar` over a circular ROB.
2. **Load/Store Queue:** Store-to-load forwarding (STLF), 16-entry PC-indexed Predictive Store Forwarding (PSF), and 4K-aliasing penalties.
3. **Cache hierarchy & MLP:** 3-level set-associative LRU caches (L1D / L2 / L3 / DRAM) with finite L1 Miss Status Holding Registers (MSHRs) tracking real Memory-Level Parallelism (`avg_MLP`).
4. **Address translation:** 2-level LRU dTLB (L1 64-entry + L2 2048-entry with L2 hit penalty).
5. **Prefetching:** PC-indexed hardware stride prefetcher *plus* non-faulting software `prefetcht0`/`t1`/`t2`/`nta` simulation consuming MSHRs.
6. **Speculative branch prediction:** Tournament Bimodal/GShare + 128-entry polarity-aware loop-exit predictor with true out-of-order speculative dispatch and mispredict flush recovery.

### Recovering exact silicon floors under desktop noise (`heather obj fit`)

`heather obj fit` (`crates/cli/src/perf_fit.rs`) runs 17 self-contained x86-64 micro-probes using `perf_event_open` (`RDPRU`/`RDTSCP` fallbacks) and fits the **5th-percentile (`p5`) physical floor** rather than the mean or median. On a noisy desktop Zen 3 (where `load_l1_lat`'s median spiked to `6.30` with IQR `8.76`), `p5` still cleanly recovered `4.21 → 4` cycles, along with exact floors across 16 of 17 parameters (`alu=1`, `lea_simple=1`, `lea_complex=2`, `shift=1`, `mul=3`, `div=15` vs LLVM's 17, `popcnt=1`, `tzcnt=2`, `lzcnt=1`, `bswap=1`, `cmov=1`, `stlf=6` vs LLVM's 5, `L1=4`, `L2=12`, `L3=45`, `DRAM=464`, effective `branch_mispredict_cost=17`).

---

## 3. Case Study #1: The 11-Cycle Late-Operand `LEA` Discovery

This is the clearest single demonstration of why a calibrated out-of-order model beats textbook compiler heuristics.

During our Track 1 instruction-selection pass (`mul_pow2` in `lib/native/function_ir/function_ir_lower.hthr`), we taught Heather to fold `2 * i + step` into a single x86-64 scaled `LEA` instruction. On `eytzinger_lower_bound`, the hot loop shrank by 1 instruction:

```asm
; Before (Phase A2: 11 instructions/iter in loop body)
  mov    r10, r8
  shl    r10, 0x3
  prefetcht0 BYTE PTR [rdi + r10*8]
  mov    r10, QWORD PTR [rdi + r8*8]   ; <-- L1 (4c), L2 (12c), or L3 (45c) load!
  cmp    r10, rdx
  mov    r10d, 0x0
  setb   r10b
  shl    r8, 1                         ; <-- does NOT depend on r10!
  add    r8, r10                       ; <-- 1-cycle edge from late r10 -> r8
  add    r9, -1
  jmp    loop_head

; After (Phase B: 10 instructions/iter in loop body, smaller & fewer µops)
  mov    r10, r8
  shl    r10, 0x3
  prefetcht0 BYTE PTR [rdi + r10*8]
  mov    r10, QWORD PTR [rdi + r8*8]
  cmp    r10, rdx
  mov    r10d, 0x0
  setb   r10b
  lea    r8, [r10 + r8*2]              ; <-- 2-cycle complex LEA waits for BOTH r8 AND late r10!
  add    r9, -1
  jmp    loop_head
```

Every static heuristic in a traditional compiler celebrates this transformation: fewer instructions, fewer µops, smaller code (`184 → 135 B` total). And at **L1 (`N = 1023`)** and **L2 (`N = 16,383`)**, `lea` indeed wins by **+5–6%** (`80.8 → 76.8 cyc` and `118.5 → 112.2 cyc`).

**At L3 (`N = 524,287`, 4 MiB), hardware slowed down by `+11.07 cycles/call`—and `M_full` predicted it to within `0.17 cycles`:**

| Version (`eytzinger:524287`, 4 MiB L3) | `M_full` predicted | Zen 3 `hw_net` | Prediction error | `avg_MLP` | `insns/call` (pred / hw) |
|---|---:|---:|---:|---:|---:|
| `shl r8, 1; add r8, r10` (Phase A2) | **`213.05 cyc`** | **`213.99 cyc`** | **`-0.4%`** | `2.50` | `334.0 / 334.0` (`+0.0%`) |
| `lea r8, [r10 + r8*2]` (Phase B) | **`224.29 cyc`** | **`225.06 cyc`** | **`-0.3%`** | `2.25` | `309.0 / 309.0` (`+0.0%`) |
| **Delta (`lea` vs `shl+add`)** | **`+11.24 cyc`** | **`+11.07 cyc`** | **`0.17 cyc` gap** | **`-0.25`** | **`-25.0 insns`** |

### Why it happens (the critical-path physics)

```text
  With `shl + add`:
    r8 (ready 45c early) ──► shl r8, 1 (1c, off critical path!) ─────────┐
                                                                         ▼
    [rdi + r8*8] (45c L3) ──► cmp (1c) ──► setb r10b (1c) ──► add r8, r10 (1c) ──► next r8
                                                               └─ critical edge: 1 cyc

  With complex `lea [r10 + r8*2]`:
    r8 (ready 45c early) ────────────────────────────────────────────────┐
                                                                         ▼
    [rdi + r8*8] (45c L3) ──► cmp (1c) ──► setb r10b (1c) ──► lea r8,[r10+r8*2] (2c) ──► next r8
                                                               └─ critical edge: 2 cyc (+1c/level!)
```

- On Zen 3, a scaled `LEA` (`base + index*scale`) is a **2-cycle complex LEA**, whereas `shl` (1c) and `add` (1c) are each 1-cycle ALU ops.
- Because `r8` is already known ~45 cycles before the L3 load returns, `shl r8, 1` executes completely *off* the critical path; the moment `setb r10b` lands, `add r8, r10` takes **1 cycle** to feed the next level's load and prefetch address.
- Fusing them into `lea r8, [r10 + r8*2]` pulls the 2-cycle complex LEA *onto* the late-arriving `r10` chain, adding `+1 cycle` per L3 level and reducing in-flight prefetch overlap (`avg_MLP` drops `2.50 → 2.25`, `ROB` stall cycles rise `183.9 → 196.1`).

The takeaway: an unconditional peephole (`always fold 2*x + y -> lea`) cannot be optimal across both L1 and L3, while a model-guided selector (`M_core`/`M_full`) sees immediately that `r10` arrives late off a load-compare chain and leaves `shl + add` unfused on latency-critical loops.

---

## 4. Case Study #2: Speculative-MLP Crossover & Beating GCC `-O3` by 2.33× at L3

A second counter-intuitive effect emerged when validating Heather's `eytzinger_lower_bound` against `gcc -O3 -march=znver3`:

1. **Before branchless lowering (L1 & L2):** Heather's original `if v < x { 1 } else { 0 }` emitted a data-dependent `jae` branch (~50% unpredictable), losing to branchless GCC `-O3` by **1.86×** at L1 (`182.8` vs `98.0 cyc`) and **1.62×** at L2 (`248.5` vs `153.8 cyc`).
2. **The L2→L3 crossover:** At L3 (4 MiB, `load_l3 = 45 cyc > misp = 17 cyc`), *branchy* Heather suddenly **beat** branchless GCC `-O3` (`466.8` vs `523.8 cyc`, `0.89×`)—and `M_full` reproduced the flip (`482.6` vs `528.7 cyc`, `0.91×`) purely from out-of-order speculative dispatch + MSHRs with zero special-casing! On the 50% right guesses, the branch predictor speculatively launched the *next* level's 45-cycle L3 load in parallel; branchless `cmov`/`setb` serialized every L3 load.
3. **Proving it & then beating both with verified `PREFETCHT0`:** We proved the exact **Speculative-MLP vs. Branchless Crossover Theorem** and **MSHR Monotonicity Theorem** in Heather with zero axioms ([`lib/native/perf/speculative_mlp_proofs.hthr`](../../lib/native/perf/speculative_mlp_proofs.hthr)), then added **zero-axiom `PREFETCHT0` tree-stride prefetching** ([`lib/native/bytes_level/bytes_level_prefetch.hthr`](../../lib/native/bytes_level/bytes_level_prefetch.hthr)) alongside branchless `setb`. That combines `0.00` branch misses with `2.25–2.75×` real hardware MLP, dropping L3 from **`523.8 cyc` (branchless GCC `-O3`)** and **`458.1 cyc` (branchy `master`)** down to **`214–225 cyc` (2.33–2.45× faster than GCC `-O3`)**.

---

## 5. Benchmark Summary Across All 59 Certified Kernels (Zen 3)

All numbers below are freshly measured, paired `heather obj sim --cpu zen3 --validate` runs (best-of-3 `hw_net` empty-callee-subtracted cycles, every checksum OK) comparing `master` (`bbb84035b`) → Phase A+A2 (`8acd6d657`) → Final (`f27b758c9`).

- **All 59/59 certified linked kernels (`crates/linked/generated/*.s`):** **`104,325 B → 98,799 B`** (`-5,526 B / -5.30%` vs `master`; `-8,057 B / -7.54%` vs Phase A2), including `cutsat_solve` (`21,581 → 18,140 B`, `-15.9%`), `cc_solve` (`11,850 → 10,950 B`, `-7.6%`), `lex_numeral` (`2,162 → 1,431 B`, `-33.8%`), `lex_escape_step` (`922 → 639 B`, `-30.7%`), and `rh_insert` (`1,261 → 1,028 B`, `-18.5%`).

| Kernel | Workload | Bytes (`master → final`) | `master` hw | Phase A2 hw | **Final hw** | **Speedup vs `master`** | `M_full` pred | Branch misses (`master → final`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `eytzinger_has` | `eytzinger:1023` (L1) | `403 → 227 B` | `229.45` | `88.79` | **`85.17 cyc`** | **2.69×** | `98.44` | `5.84 → 0.00` |
| `sparse_has` | `sparse:1024` (L1) | `67 → 54 B` | `22.50` | `9.24` | **`9.55 cyc`** | **2.36×** | `12.04` | `0.32 → 0.00` |
| `stree_lower_bound` | `stree:1024` (L1) | `505 → 343 B` | `168.84` | `168.77` | **`76.03 cyc`** | **2.22×** | `68.01` | `3.39 → 0.58` |
| `stree_lower_bound` | `stree:16384` (L2) | `505 → 343 B` | `246.82` | `246.71` | **`112.15 cyc`** | **2.20×** | `106.35` | `5.33 → 0.64` |
| `eytzinger_lower_bound` | `eytzinger:1023` (L1) | `172 → 135 B` | `166.55` | `80.76` | **`76.77 cyc`** | **2.17×** | `90.05` | `5.01 → 0.00` |
| `eytzinger_lower_bound` | `eytzinger:16383` (L2) | `172 → 135 B` | `233.37` | `118.46` | **`112.24 cyc`** | **2.08×** | `126.08` | `7.67 → 0.00` |
| `eytzinger_lower_bound` | `eytzinger:524287` (L3) | `172 → 135 B` | `458.06` | `213.99` | **`225.06 cyc`** | **2.04×** | `224.29` | `10.24 → 0.00` |
| `swiss_flat_get_or` | `swiss-miss:1024` (L1) | `716 → 528 B` | `43.61` | `26.60` | **`26.68 cyc`** | **1.63×** | `26.92` | `0.30 → 0.28` |
| `uf_find` | `uf:4096` | `86 → 80 B` | `43.06` | `39.36` | **`38.94 cyc`** | **1.11×** | `35.16` | `0.70 → 0.65` |
| `swiss_flat_get_or` | `swiss:1024` (L1 hit) | `716 → 528 B` | `41.24` | `36.14` | **`38.08 cyc`** | **1.08×** | `34.08` | `0.05 → 0.04` |
| `rh_get_or` | `rh-miss:1024` (L1) | `359 → 336 B` | `48.32` | `48.70` | **`46.13 cyc`** | **1.05×** | `42.93` | `0.94 → 1.02` |
| `rh_get_or` | `rh:1024` (L1 hit) | `359 → 336 B` | `35.56` | `35.34` | **`36.70 cyc`** | **0.97×** | `31.78` | `0.50 → 0.48` |

### Spotlight: How `stree_lower_bound` got 2.22× faster purely from proofs

`stree_lower_bound` searches an implicit B=8 64-byte-node `StaticBTree`, indexing `keys[(node << 3) + lane]` inside an inner loop. In `master`, every lane read had an explicit runtime bounds check (`65.2` conditional branches/call, `3.39` branch misses/call). By propagating multi-fact loop-header invariants (`HeaderFact`: `HEqual`, `HConst`, `HShr`, `HNonZero`, `HBelow` in `bytes_level_replay.hthr`) together with zero-axiom strided bounds theorems (`shl_below_of_lt_shr`, `shl_add_below_of_lt_shr` in `function_ir_rules.hthr`), the proved replayer discharged those checks automatically—cutting conditional branches by **81.6%** (`65.2 → 12.0`), branch misses by **83.1%** (`3.39 → 0.58`), instructions by **30.8%** (`368.3 → 254.9`), and cycles by **2.22×** (`168.84 → 76.03 cyc`).

---

## 6. Tooling Showcase

### 6.1 Assembly Performance Heatmaps (`heather obj perf --heatmap`)

`heather obj perf --heatmap` decodes any ELF64 `.o` (Heather or GCC `-O3`), computes exact backwards critical-path DAGs per basic block, detects natural loops, and renders ANSI 256-color bars, parseable `heather.perf.heatmap.v1` JSON (`--heatmap-json`), or a standalone interactive HTML diff view (`--heatmap-html out.html --compare gcc.o`).

Here is verbatim output on `eytzinger_lower_bound`'s inner loop (`BB4`)—the exact 4-instruction critical chain from Case Study #1 jumps off the screen:

```text
heatmap: eytzinger_lower_bound  [profile=zen3, misp=50%]
  summary: 40 insns, 42 uops, 135 B (5 fetch win, cov: full (135 B)) │ crit=15 cyc, thr=7.00 cyc │ 0 spills, 4 jcc, 1 loop
  loop #0: [0x1e..=0x50] BBs [2, 3, 4] │ 15 insns, 15 uops, 52 B, 2 inner-jcc │ per-iter crit=8 thr=2.50

  ── BB4 [0x2b..0x52) [LOOP #0 depth=1] ── 10 insns, 10 uops, 39 B · crit=8 thr=1.67 pred=8.00 (latency)
  0x002b  4d 89 c2           mov r10, r8                     0     1      -                  ░░░░░░░░░░   0.3
  0x002e  49 c1 e2 03        shl r10, 3                      1     1      -  ALU             █░░░░░░░░░   1.2
  0x0032  42 0f 18 0c d7     prefetcht0 [rdi + r10*8]        1     1      -  LD              █░░░░░░░░░   1.4
  0x0037  4e 8b 14 c7        mov r10, [rdi + r8*8]           4     1      -  CRIT LD         █████░░░░░   8.0
  0x003b  49 39 d2           cmp r10, rdx                    1     1      -  CRIT ALU        █░░░░░░░░░   2.0
  0x003e  41 ba 00 00 00 00  mov r10d, 0                     1     1      -  ALU             █░░░░░░░░░   1.2
  0x0044  41 0f 92 c2        setb r10b                       1     1      -  CRIT ALU        █░░░░░░░░░   2.0
  0x0048  4f 8d 04 42        lea r8, [r10 + r8*2]            2     1      -  CRIT ALU        ███░░░░░░░   4.0
  0x004c  49 83 c1 ff        add r9, -1                      1     1      -  ALU             █░░░░░░░░░   1.2
  0x0050  eb cc              jmp -0x34                       0     1      -  BR              █░░░░░░░░░   1.0
```

### 6.2 Optimizer Waterfall & "Blocked by Missing Proof" (`--explain-optimizer=all`)

When you pass `--explain-optimizer=all` (or `=json` for `heather.perf.explain.v1`) to `heather native owned`, Heather scores the real emitted x86-64 bytes at every pipeline stage (`unoptimized → loop + word passes → replay rules → short jumps (final)`) strictly outside the certificate, and ranks every unpruned branch and unmet rule premise by **loop-depth-weighted Zen 3 cycle impact**.

Running it on `rh_get_or` immediately explains why `rh_get_or` still has untapped headroom—without reading a single line of assembly:

```text
pass impact (zen3, misp=50%, measured on emitted x86-64 bytes):
  stage                   bytes  insns   uops spills   jcc   crit  exp@misp  delta vs prev
  ──────────────────────────────────────────────────────────────────────────────────────
  unoptimized               421    106    108      8    11     15     89.50  (baseline)
  loop + word passes        421    106    108      8    11     15     89.50  no change
  replay rules              387     96     98      8    10     15     81.34  -34 B, -10 uops, -1 jcc, -8.16 exp-misp cyc
  short jumps (final)       336     96     98      8    10     15     81.34  -51 B
  ──────────────────────────────────────────────────────────────────────────────────────
  total delta: -85 B (-20.2%), -10 insns, -10 uops, 0 spills, -1 jcc, 0 crit cyc, -8.16 exp-misp cyc

blocked by missing proof (top 8 of 15, ranked by zen3 impact):
  rt   lp   est cyc  kind            expression                       blocked rules / hint
  ────────────────────────────────────────────────────────────────────────────────────────────────
  r0   L1      60.0  unpruned_branch t100 = t97 == t58                prune_branch
  r0   L1      60.0  unpruned_branch t103 = ((t60 << 1) + 1) < t57    prune_branch   <-- kv[2*slot + 1]
  r0   L1      60.0  rule_miss       t79 = 0 < t62                    below_yes, below_no
  r0   L1      60.0  unpruned_branch t79 = 0 < t62                    prune_branch
  r0   L1      60.0  unpruned_branch t80 = t60 < t55                  prune_branch   <-- meta[slot]
  ...
  r0   L1      60.0  unpruned_branch t92 = (t60 << 1) < t57           prune_branch   <-- kv[2*slot]
```

Those three `unpruned_branch` lines pinpoint the exact three hot-loop bounds checks (`meta[slot]`, `kv[2*slot]`, `kv[2*slot+1]`) holding `rh_get_or` back—the same family of strided bounds checks whose elimination just gave `stree_lower_bound` its 2.22× speedup.

### 6.3 Abductive `bv_decide` Superoptimizer (`heather obj superopt`)

Ordinary superoptimizers only search for unconditional identities (`A = B` on all inputs). In a proof-carrying compiler, the biggest wins are almost always **guarded** (`P → A = B`), because the program's invariants or preconditions already supply `P`.

`heather obj superopt` (`crates/cli/src/perf_superopt.rs`) enumerates observational-equivalence classes bottom-up, scores candidates under `M_core(cpu)` (modeling Zen 3 latencies, µops, byte sizes, and scaled `LEA`), abduces weakest preconditions `P` from a structured lattice when `--abduce` is passed, and emits standalone zero-axiom `by bv_decide()` theorems verified with `--deny-axioms` (`--verify`):

```text
$ heather obj superopt --expr "(x & (y - 1)) < y" --cpu zen3 --abduce --verify
superopt  [width=u64, profile=zen3, explored=13777, unique=7224]
  target:      ((x & (y - 1)) < y)  (ops=3, lat=4 cyc, uops=4, ~13 B)
  rewrite:     1                    (ops=0, lat=1 cyc [-3], uops=1 [-3], ~5 B [-8])
  abduced P:   y != 0               (covers 99.8% of inputs)

  theorem superopt_rewrite(x, y: u64, h: y.eq_bit((0: u64)) = False):
    ((x & (y - (1: u64)))).unsigned_lt_bit(y) = True { by bv_decide() }
```

```text
$ heather obj superopt --expr "((x << 3) >> 3)" --cpu zen3 --abduce --verify
superopt  [width=u64, profile=zen3, explored=21046, unique=213]
  target:      ((x << 3) >> 3)      (ops=2, lat=2 cyc, uops=2, ~8 B)
  rewrite:     x                    (ops=0, lat=0 cyc [-2], uops=0 [-2], ~0 B [-8])
  abduced P:   x < 0x2000000000000000

  theorem superopt_rewrite(x: u64, h: x.unsigned_lt_bit((0x2000000000000000: u64)) = True):
    ((((x) << 3)) >> 3) = x { by bv_decide() }
```

Notice that the first example automatically rediscovered the exact SwissTable bitmask bounds lemma (`y != 0 → (x & (y - 1)) < y = True`) that eliminated `swiss_flat_get_or`'s `ctrl` bounds check!

---

## 7. Formal Performance Theorems (Zero Axioms)

Alongside the empirical `M_full(θ)` simulator, Layer 1 and Layer 2 prove **universal (`∀ x`) performance bounds** directly in Heather (`--deny-axioms`):

| Module | What is proved (zero axioms) |
|---|---|
| [`lib/native/perf/perf_trace.hthr`](../../lib/native/perf/perf_trace.hthr) | Trace & 64B cache-line automata, **Mattson's LRU inclusion theorem** (fewer misses across *all* LRU capacities), working-set exactness, and pigeonhole miss cap. |
| [`lib/native/perf/x86_64_cost.hthr`](../../lib/native/perf/x86_64_cost.hthr) | Parametric `CoreProfile(θ)` (`zen3`, `golden_cove`, `unit`), discrete-event DAG + port-pressure cost, branch-vs-branchless crossover theorem, and an end-to-end **superoptimizer cost + functional certificate** (`LEA` vs `SHL+ADD`). |
| [`lib/native/perf/bytes_level_trace.hthr`](../../lib/native/perf/bytes_level_trace.hthr) | Instrumented `bytes_level` execution with exact erasure (`program_run_traced_erases`) and static-to-dynamic cache-line / LRU / branch bounds. |
| [`lib/native/perf/sparse_cache_proofs.hthr`](../../lib/native/perf/sparse_cache_proofs.hthr) | Briggs–Torczon `SparseSet` touches `≤ 2` 64B cache lines on any input (`0` on range miss, `≤ 1` on `idx ≥ n`); 64-ary `BitTree` fits permanently in `≤ 9` cache lines. |
| [`lib/native/perf/eytzinger_cache_proofs.hthr`](../../lib/native/perf/eytzinger_cache_proofs.hthr) | Eytzinger top-3 tree levels (`i ∈ 1..7`) collapse into 1 cache line (`≤ max(1, d - 2)` lines for any `d`-step search, strictly beating classic binary search). |
| [`lib/native/perf/speculative_mlp_proofs.hthr`](../../lib/native/perf/speculative_mlp_proofs.hthr) | **Speculative-MLP vs. Branchless Crossover** (characterizing the exact L2→L3 threshold where speculative branches beat serialized `cmov`) and **MSHR Monotonicity**. |

---

## 8. Try It Yourself

All commands run directly from the repository root (with a built `heather` binary):

```sh
# 1. Calibrate local CPU timing floors (p5 across 17 probes)
heather obj fit --cpu zen3 --out /tmp/host_zen3.json

# 2. Assembly performance heatmap (terminal, JSON, or interactive HTML)
as -o /tmp/eytz.o crates/linked/generated/eytzinger_lower_bound.s
heather obj perf /tmp/eytz.o --cpu zen3 --heatmap
heather obj perf /tmp/eytz.o --cpu zen3 --heatmap-html /tmp/eytz.html

# 3. Full M_full(θ) OoO simulation + 5-counter Linux perf hardware validation
as -o /tmp/stree.o crates/linked/generated/stree_lower_bound.s
heather obj sim /tmp/stree.o --cpu zen3 --workload stree:1024 --validate

# 4. 4-stage optimizer waterfall + cost-ranked "blocked by missing proof"
heather native owned lib/native/data/robin_hood_native.hthr rh_get_or \
  -o /tmp/rh.s --explain-optimizer=all --limits dev

# 5. Abductive bv_decide superoptimizer with zero-axiom kernel verification
heather obj superopt --expr "(x & (y - 1)) < y" --cpu zen3 --abduce --verify
heather obj superopt --list-presets
```
