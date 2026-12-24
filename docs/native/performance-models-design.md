# Mechanistic performance models, calibration, and proof-carrying optimization

**This is the design for the previous compiler.** [A model of the processor](processor-model-design.md) takes its place, and says what is built today.

Status: **design draft** (2026-12-13, updated 2026-12-14). Complements
[`docs/native/performance-modeling-showcase.md`](performance-modeling-showcase.md)
(Zen 3 field report, late-operand `LEA` case study & live tooling showcase),
[`docs/native/perf-and-optimizer-next-areas.md`](perf-and-optimizer-next-areas.md)
(prioritized next areas),
[`docs/native/optimizer-design.md`](optimizer-design.md) (plan-replayer
architecture), [`bench`](../../bench/README.md)
(measured native benchmarks), and
[`docs/surveys/verified-high-perf-data-structures-survey.md`](../surveys/verified-high-perf-data-structures-survey.md)
(high-performance verified data structures).

---

## 1. Thesis: why build an intricate, calibrated model instead of heuristics?

Production compilers (LLVM, GCC) guide optimization with hundreds of scattered,
ad-hoc heuristics: magic constants in target cost tables, brittle inline
thresholds, hardcoded pass orderings, and hand-tuned loop-unroll factors. Those
heuristics exist largely for historical economic reasons—when human engineering
time was the scarce resource, maintaining a clean, modular microarchitectural
model, an empirical system-identification loop, and formal correctness/cost
machinery alongside a compiler was prohibitively expensive.

Two things change that tradeoff for Heather:

1. **Good software is now cheap; crisp abstractions and checkability are what
   compound.** With AI-assisted engineering and proof authoring, we do not have
   to settle for crude heuristics bolted onto a monolithic optimizer. We can
   afford a principled, intricate, white-box performance model—and we can afford
   to maintain its empirical calibration and formal theorems alongside the
   compiler.
2. **Microarchitectural performance is intricate, not mystifying.** A modern
   out-of-order CPU has billions of transistors, yet when you abstract away
   circuit-level implementation details and work at the architectural/µop trace
   level, almost all real performance behavior comes from a small set of clean,
   composable state machines: µop latency & execution ports, a bounded
   out-of-order window, a store buffer, a set-associative cache hierarchy with
   a stride/stream prefetcher and finite miss buffers (MSHRs), and a branch
   predictor.

Crucially, Heather's trust boundary already separates **untrusted search** from
**kernel-checked replay** ([`PRINCIPLES.md`](../../PRINCIPLES.md) §2,
[`optimizer-design.md`](optimizer-design.md) §1). Adding a rich performance
model and fitting it to real silicon **never touches soundness**:

- Functional correctness (`EndToEnd`, `bytes_level_replay`) stays zero-axiom and
  independent of any hardware timing assumption.
- Performance claims are explicit, parameterized theorems: *"for machine model
  `M(θ)`, function `f` is cheaper than `g` on all inputs satisfying `Inv`."*
- Empirical calibration against hardware performance counters tells us how
  closely `M(θ)` tracks a real CPU—and when it disagrees, the residual pinpoints
  a missing mechanism rather than leaving us guessing at compiler flags.

---

## 2. Architecture: one trace, layered models, empirical calibration

Functional semantics and performance modeling share the same execution trace
(over `bytes_level` or `x86_64`), but never contaminate each other:

```text
                       owned fn / bytes_level / x86_64  (or lifted GCC .o via lift-obj)
                                          │
                  ┌───────────────────────┴────────────────────────┐
                  ▼                                                ▼
       Functional Semantics                              Trace Observer (pure)
       (trusted ISA / IR meaning)                        emits: instructions, regs/flags,
       → EndToEnd, zero axioms                           branch outcomes, memory addrs
                                                                   │
                       ┌───────────────────────────────────────────┼───────────────────────────────┐
                       ▼                                           ▼                               ▼
          Layer 0: Detailed Fitted Model               Layer 1: Compositional Models       Layer 1b: Leakage Model
          M_full(θ) — OoO + ports + caches +           • M_dag: latency & port pressure    • Constant-time observer
          prefetcher + MSHRs + branch pred             • M_cache: cache lines / LRU misses   (branch & addr trace
                       │                               • M_branch: branch vs CMOV model      independent of secret)
                       │                                           │
          ┌────────────┴────────────┐                              ▼
          ▼                         ▼                  Layer 2: Bridging & Dominance Proofs
   Untrusted Guidance       Empirical Fitting          • Monotonicity / Mattson inclusion
   • e-graph extraction     • Microbench probe suite   • Cost-comparison certificates:
   • instruction scheduling • perf/RDPMC residuals       ∀ x, Inv x → cost(M, f x) ≤ cost(M, g x)
   • layout / algo choice   • Fit θ & diagnose gaps    • Superoptimizer certificates (P → A = B, cost B < cost A)
```

### Why the layered split matters

If you try to prove universal (`∀ x`) theorems directly over a 10-subsystem
out-of-order CPU simulator, proofs will drown in state-space bookkeeping.
Instead, each layer plays to its strength:

| Layer | Role | How it is used |
|---|---|---|
| **Layer 0: `M_full(θ)`** | High-fidelity mechanistic predictor (OoO window, ports, store forwarding, multi-level cache, prefetcher, MSHRs, branch predictor). | Runs fast (compiled natively via `owned fn` or Rust) as the **untrusted cost oracle** for searchers, schedulers, layout selectors, and `heather perf-obj`. Calibrated empirically against hardware counters. |
| **Layer 1: Compositional projections** (`M_dag`, `M_cache`, `M_branch`) | Clean mathematical models of individual bottlenecks (DAG latency/port work, distinct cache lines / LRU misses, branch misprediction cost). | Target of **universal performance proofs** (`∀ x, Inv x → ...`) for data structures, loops, and algorithmic rewrites. |
| **Layer 2: Dominance & bridging theorems** | Theorems connecting Layer 1 improvements to richer models, plus decidable ground cost proofs on concrete basic blocks. | E.g., Mattson's stack-distance / inclusion theorem (proving fewer misses across *all* LRU cache sizes), DAG monotonicity, branch-vs-`CMOV` crossover inequalities, and `refl`-checked straight-line superoptimizer cost drops. |

---

## 3. Anatomy of the mechanistic performance model (`M_full(θ)`)

Abstracted above transistor circuitry, a modern x86-64 core + memory system
factors into six small, deterministic state machines parameterized by a concrete
`MachineProfile` record `θ`:

### 3.1 Instruction → µop decomposition & execution ports

Each modeled `x86_64` instruction maps to a small descriptor (matching the
vocabulary of `uops.info` / `uiCA` / `OSACA`):
- **µop breakdown:** list of `(port_mask, latency, is_load, is_store)` entries.
- **Zero-latency idioms & special cases:** `xor r, r` (dependency-breaking zero
  idiom), reg-to-reg `mov` elimination, `cmp`/`test` + `jcc` macro-fusion,
  partial-register or false-dependency quirks (e.g., older `popcnt`/`tzcnt`
  false destination dependencies).
- **Front-end footprint:** encoded instruction length (already exact in
  `x86_64.hthr`'s `assemble`!), fetch-window crossings (16B/32B boundaries),
  decode width, and loop-stream / µop-cache capacity.

### 3.2 Out-of-order core (ROB + dependency DAG + port contention)

Rather than simulating every pipeline flip-flop, a **discrete-event ready-time
model** tracks:
- `reg_ready : Reg → Cycle` (and `flags_ready : Cycle`): earliest cycle each
  architectural register's value becomes available after register renaming.
- `rob : RingQueue<Cycle>` of capacity `θ.rob_size`: retirement timestamps,
  stalling dispatch whenever the oldest uncommitted µop has not retired.
- `issue_width` / `retire_width`: maximum µops entering/leaving per cycle.
- **Port scheduler:** per-port availability counters (or steady-state fractional
  port allocation for tight loops, following `uiCA`'s analytical port model).

For straight-line blocks and steady-state loops, this cleanly separates
**latency-bound** code (long serial dependency chains) from **throughput-bound**
code (port saturation) and **front-end-bound** code (decode/fetch limits).

### 3.3 Store buffer & store-to-load forwarding

A tiny FIFO of recent stores `(addr, width, ready_cycle)` of length
`θ.store_buf_size`:
- Exact address & width match → fast store-to-load forwarding latency
  (`θ.stlf_fast`, typically ~4–5 cycles).
- Partial overlap (e.g., narrow store followed by wide load) or 4K-page-offset
  aliasing (`(store_addr ^ load_addr) & 0xfff == 0`) → forwarding failure
  penalty (`θ.stlf_stall`, ~12–18 cycles).
- Full store buffer stalls subsequent stores.

This tiny state machine explains a huge fraction of "mysterious" microkernel
slowdowns that simpler models miss completely.

### 3.4 Cache hierarchy, MSHRs, and Memory-Level Parallelism (MLP)

Each cache level (`L1D`, `L2`, `L3`) is a small functional table parameterized
by `(line_bytes, num_sets, ways, hit_latency, replacement)`:
- **Cache line index:** `addr >> log2(line_bytes)` (64-byte lines on x86-64).
- **Set-associative tag array:** LRU, tree-PLRU, or parameterized abstract
  policy, capturing capacity misses *and* power-of-two conflict misses (a classic
  trap in hash tables and multi-array layouts).
- **MSHR / fill-buffer pool (`θ.l1_mshrs`):** tracks up to $K$ (e.g., 10–16)
  simultaneously in-flight cache misses. If two independent loads miss L1D at
  cycle $t$, they overlap in memory latency instead of summing—capturing why
  batched lookups, unrolled probes, and SoA scans hide latency while pointer
  chasing cannot.
- **TLB model:** a small set-associative page table (`addr >> 12`, plus optional
  2 MiB huge-page support) for large working sets.

### 3.5 Hardware prefetcher

For data structures, modeling caches *without* a prefetcher misleads you badly:
sequential scans and Eytzinger arrays look far worse than they really are. A
clean stride/stream prefetcher state is only a few dozen lines:
- Tracks a bounded table of recent per-page (or per-PC) miss addresses.
- When 2–3 misses exhibit a consistent stride $\Delta$ within a page (e.g.,
  `+64`, `+128`, or streaming forward/backward), emits speculative prefetches
  ahead by distance `θ.prefetch_depth`, populating L1D/L2 before the demand load
  arrives (subject to bandwidth/MSHR limits).

### 3.6 Branch predictor

A small configurable predictor (e.g., bimodal table + local/global history
GShare, or a lightweight TAGE-lite table) paired with `θ.branch_mispredict_cost`
(~14–19 cycles):
- On a misprediction, flushes speculative dispatch and stalls front-end fetch by
  `θ.branch_mispredict_cost` (or until the branch resolves, whichever is later).
- Directly illuminates the **branch vs. `CMOV`** tradeoff: `CMOV` eliminates
  misprediction cliffs at the cost of joining both arms into a single data
  dependency chain in the OoO model.

---

## 4. Empirical fitting: turning hardware into training data for the model

A white-box model with guessed parameters drifts out of touch with reality. A
black-box neural predictor (like Ithemal) fits hardware well on its training
distribution, but you cannot inspect *why* it made a prediction or prove
theorems about it.

**Gray-box system identification** gives us the best of both worlds: the
*structure* of `M_full(θ)` is transparent, compositional, and formalizable, while
its *parameters* `θ` combine clean published priors with local hardware fitting.

### 4.0 Online microarchitecture databases vs. noise-resistant local fitting

Most workstation and CI hosts are noisy (boost clocks scaling from 0.5–4.7 GHz,
background processes, SMT siblings). Fortunately, we do **not** need to
re-measure basic instruction timings on a noisy desktop:

- **Licensing and clean provenance boundary for prior profiles:**
  - **LLVM `X86Sched*.td` (`Apache-2.0 WITH LLVM-exception`):** Cleanly
    compatible with Heather (`MIT OR Apache-2.0`) when derived outputs are kept
    in an isolated, clearly attributed directory. Offline script
    [`scripts/import-llvm-sched`](../../scripts/import-llvm-sched) extracts
    machine-readable JSON priors into [`profiles/llvm/`](../../profiles/llvm/)
    (`zen2`, `zen3`, `zen4`, `skylake`, `icelake`, `alderlake`,
    `sapphire_rapids`) alongside upstream [`LICENSE-LLVM.txt`](../../profiles/llvm/LICENSE-LLVM.txt)
    and commit-pinned provenance in [`profiles/llvm/README.md`](../../profiles/llvm/README.md).
    Heather loads `profiles/llvm/<slug>.json` dynamically from disk (never
    embedded via `include_str!` into the dual-licensed Rust binary).
  - **Do NOT vendor into the repository:** `uops.info` website `instructions.xml`
    dumps (no explicit OSS/CC license on the XML data file), `uiCA` (AGPL-3.0),
    or Agner Fog's instruction tables (no public redistribution/mirroring). Users
    may consult them externally or feed their own locally generated JSON via
    `--profile-file`.
- **Where online databases genuinely have gaps (requiring local delta fitting):**
  - **System-dependent memory latencies:** DRAM latency, L3 cross-CCX/ring
    latency, and TLB page-walk cost depend on RAM timings, DIMM topology, and
    OS page size, not just the CPU stepping.
  - **Dynamic memory/control heuristics:** hardware prefetcher trigger and
    distance thresholds, store-to-load forwarding edge cases (e.g., Zen 3's
    ~16-entry Predictive Store Forwarding table vs. ~6-cycle execution-stage
    store-queue STLF), and effective branch-misprediction penalties under real
    predictor footprints (often 3–4 cycles higher than LLVM's theoretical
    minimum `MispredictPenalty`).
- **Why noisy hosts can still calibrate those gaps cleanly (`heather obj fit`):**
  1. **True core-cycle counters instead of wall-clock or `RDTSC`:** `RDTSC`
     counts constant nominal frequency and is skewed by DVFS/Turbo boost.
     Linux `perf_event_open` with `exclude_kernel = 1` (`PERF_COUNT_HW_CPU_CYCLES`,
     `PERF_COUNT_HW_BRANCH_MISSES`) works unprivileged at
     `perf_event_paranoid <= 2`, and AMD Zen 2+ exposes user-space `RDPRU`
     (`APERF`, `ECX = 1`) — giving per-thread actual core cycles largely immune
     to frequency scaling and scheduling preemptions (with `RDTSCP` fallback).
  2. **Lower-quantile + paired differential sweeps:** Hardware noise is strongly
     one-sided (interrupts, cache eviction, and throttling *add* cycles; they
     cannot make silicon run faster than its physical floor). Taking the
     5th-percentile (`p5`) across short bursts of dependent chains, advancing-cursor
     Sattolo pointer-chasing rings (with `MADV_HUGEPAGE` on ≥ 2 MiB rings),
     32-slot non-PSF store-to-load chains, and aperiodic in-register xorshift64
     paired branch passes recovers all 17 core/cache/branch parameters cleanly
     even on a noisy workstation, while reporting `p50` and `IQR` honestly.

### 4.1 Phase A: targeted microbenchmark probing (identifiable parameters)

Before fitting complex kernels, run a deterministic suite of small
Heather-compiled microbenchmarks (extending
[`scripts/race`](../../bench/README.md) with `perf_event_open` /
`RDPMC` counters where available, falling back to high-precision timing):

| Probe family | What it isolates in `θ` |
|---|---|
| Dependent single-op chains (`ADD`, `IMUL`, `LEA`, `POPCNT`, `TZCNT`, `CMOV`, `BSWAP`, shifts) | Exact instruction latencies |
| $k$-way independent unrolled loops ($k = 1..8$) and mixed op pairs | Execution port masks, issue/retire width, macro-fusion, zero idioms |
| Pointer-chasing chains across sizes ($4\text{ KiB} \dots 128\text{ MiB}$) and strides ($8\text{ B} \dots 8\text{ KiB}$) | L1/L2/L3 sizes, hit latencies, associativity, TLB size/penalty, prefetcher stride thresholds |
| $k$ concurrent independent pointer-chasing chains ($k = 1..24$) | MSHR count / MLP saturation |
| Store→load distance & offset sweeps (aligned, partial overlap, 4K alias) | Store-buffer capacity and forwarding latencies/penalties |
| Sorted vs. periodic vs. PRNG branch loops | Branch misprediction penalty and predictor history/table capacity |

Because these probes isolate parameters almost one at a time, they yield an
initial machine profile `θ_0` (e.g. `profiles/zen4.json`,
`profiles/golden_cove.json`) that is already physically grounded.

### 4.2 Phase B: whole-kernel residual fitting & multi-counter loss

Next, run `M_full(θ)` on the traces of real compiled Heather kernels—`sha256`,
`crc32`, Levenshtein, `memchr8`, `uf_find`/`uf_union`, `swiss_table`, `cc_solve`,
`cutsat_solve`, `scan_token`—and compare not just total cycles, but **per-subsystem
hardware counters**:

- `cycles` vs. predicted total cycles
- `instructions` vs. predicted retired instructions (sanity check on trace fidelity)
- `L1-dcache-load-misses`, `LLC-load-misses` vs. predicted cache misses
- `branch-misses` vs. predicted mispredictions
- `stalled-cycles-frontend` / `stalled-cycles-backend` (where exposed)

Fitting `θ` against a **vector of subsystem counters** (via coordinate descent,
CMA-ES, or evolutionary/Bayesian search—or even an auto-diff continuous
relaxation for port/latency weights) prevents overfitting: a bad cache model
cannot hide behind inflated ALU latencies when `L1-dcache-load-misses` is in the
loss function.

### 4.3 Phase C: residual-driven structural refinement

The real payoff happens when fitting `θ` *fails* to drive down error on a
specific kernel:
- Suppose `M_full(θ)` predicts 4.2 cycles/iter on a hot loop, hardware measures
  6.8 cycles/iter, and `L1-dcache-load-misses` and `branch-misses` both match.
- That immediately narrows the gap to the core/front-end (e.g., an unmodeled
  macro-fusion restriction, a 32-byte fetch boundary misalignment, a false
  dependency, or a port-allocation quirk).
- You add the missing mechanism to `M_full`, add a targeted microbenchmark to
  Phase A to pin its parameter, re-fit, and verify that residuals drop across
  the entire kernel suite without regressing prior profiles.

Over time, this yields a **versioned, empirically validated library of machine
profiles** with published error bars (e.g., median & p95 prediction error across
the native benchmark suite).

---

## 5. Superoptimizer certificates: synthesizing code *and* its precondition

Heather's `bytes_level` optimizer already accepts user-registered `rule theorem`s
and discharges side conditions through `Known::establish`
([`optimizer-design.md`](optimizer-design.md) §12.2). Superoptimization slots
directly into the **untrusted searcher** half of that architecture—and Heather's
proof system lets it go far beyond unconditional peepholes:

### 5.1 Conditional (abductive) superoptimization

A standard superoptimizer rejects any shorter candidate $B$ that differs from
$A$ on even one edge case (e.g., `x == 0`, `shift >= 64`, `len >= 2^32`,
unaligned pointer, non-power-of-two capacity).

In Heather, a **conditional superoptimizer certificate** has four parts:
1. Source pattern $A$ and target pattern $B$ (in `bytes_level::Compute` or
   directly in `x86_64` instruction sequences).
2. A **semantic precondition $P$** (e.g., `y != 0`, `popcount(cap) == 1`,
   `a < 256`, `empty_slots > 0`).
3. A **kernel-checked correctness proof**: `∀ env, P env → sem(A, env) = sem(B, env)`
   (typically discharged automatically by `bv_decide` or `cutsat`).
4. An optional **cost certificate** under a profile `m`:
   `cost(m, B) < cost(m, A)` (often decidable by `refl` / `omega` for
   straight-line sequences!).

To find $P$, the untrusted searcher can run **abductive CEGIS**:
- Propose a fast sequence $B$ (via enumerative search, STOKE-style MCMC, or
  SMT synthesis guided by `M_full(θ)`).
- Ask an SMT solver for inputs where `sem(A) != sem(B)`.
- Synthesize a concise predicate $P$ from a grammar of useful facts (range
  bounds, bitmasks, alignment, power-of-two, non-zero, known-zero high bits)
  that rules out the counterexamples.
- Verify `P → A = B` in Heather (`bv_decide`), and emit the certified
  `rule theorem`.

Once synthesized, the certificate is cached as ordinary Heather code: future
compiles pay **zero search cost**—only `Known::establish` checking whether $P$
already follows from the program's invariants, followed by fast replay.

### 5.2 Direct x86-64 superoptimization

Because `x86_64.hthr` formalizes flags, `LEA`, `CMOV`, `TZCNT`/`LZCNT`/`POPCNT`,
`BSWAP`, and 32-bit zero-extending ops, superoptimization doesn't have to stop at
IR-level algebra. An untrusted x86 superoptimizer can discover:
- Multi-output flag reuse (using flags already set by `SUB`/`AND`/`SHR` instead
  of emitting a separate `TEST`/`CMP`),
- `LEA` arithmetic packing (`lea r, [a + 4*b + c]`),
- Branchless idioms using `SBB`/`ADC`/`CMOV`/`SETcc`,
- Register-pressure-reducing sequences that eliminate a spill in a tight loop
  (where the cost improvement shows up in `M_full(θ)` via fewer stack loads/stores),

and certify the resulting machine-code rewrite directly against `x86_64` step
semantics.

---

## 6. Proved performance properties: what Heather can do that LLVM cannot

Combining a formal performance model with dependent types and Heather's
proof-carrying pipeline unlocks capabilities that conventional compilers
literally cannot express soundly:

### 6.1 Invariant-driven optimization (zero UB, stronger than UB)

LLVM gets much of its speed from Undefined Behavior assumptions (`nsw`, `nuw`,
`noalias`, `inbounds`, strict aliasing) that silently miscompile if violated,
while simultaneously being blind to every high-level data-structure invariant.

In Heather, invariants are already proved in the program's spec and erased at
runtime (`∥P∥`):
- **Termination-guard elimination:** SwissTable's invariant guarantees
  `empty_count > 0`, so the probe loop is *proved* to terminate—no iteration
  counter or fallback bounds check is needed in the hot loop.
- **Bounds & tag check elimination:** Generational handles in `SlotMap`, sorted
  indices in `SortedVec`, and valid UTF-8/token spans in the lexer carry
  machine-checked invariants that `Known::establish` can consume directly.
- **UB-free aliasing & overflow optimization:** Instead of *assuming* `noalias`
  or no signed overflow, the optimizer *requests* `Heap::Apart` or range proofs,
  getting LLVM-grade (or stronger) hoisting/reordering with zero UB.

### 6.2 Proof-carrying cost comparisons & non-regression certificates

For a data structure or hot kernel, we can prove theorems parameterized by a
cost model `M`:
- **Comparative efficiency:**
  `∀ x, Inv x → cost(M, fast_impl x) ≤ cost(M, baseline_impl x)`
  (for example: proving that an optimized `bytes_level` plan never increases
  worst-case port pressure or stack spills on any valid input, or that an
  Eytzinger binary search causes fewer cache-line misses than classic binary
  search under an LRU cache model).
- **Cache-oblivious & uniform LRU bounds:** Using Mattson's inclusion property
  for LRU caches, a structural proof about cache-line reuse distances yields a
  miss bound that holds simultaneously for *every* LRU cache capacity.
- **Exact branch-vs-branchless crossover theorems:** Prove under `M_branch + M_dag`
  the exact misprediction-rate threshold $p^*$ where a `CMOV` implementation
  beats a branching implementation—making the choice principled instead of
  guesswork.
- **Amortized & worst-case bounds (WCET):** Prove potential-function bounds
  (union-find, growable arena `Vec`, dynamic table resizing) or strict per-call
  upper bounds directly on the compiled `bytes_level` / `x86_64` trace.

### 6.3 Data-structure & layout superoptimization (semantic refinement + cost)

LLVM operates inside one fixed memory layout and algorithm. In Heather, two
completely different data representations—AoS vs. SoA, bit-packed niche
`WordRepr` vs. unpacked structs, linear scan vs. SWAR vs. binary search,
branchy vs. branchless—can share one functional specification via a refinement
theorem.

With a calibrated cost model `M_full(θ)` and a workload profile (expected size
$N$, hit rate, key distribution):
- An untrusted search explores layout/algorithm variants (or hybrid dispatch
  thresholds, e.g., linear scan for $N \le K$, Eytzinger for $N > K$).
- `M_full(θ)` scores each candidate (capturing cache-line touches, prefetcher
  friendliness, MLP, and branch mispredictions).
- Heather certifies the winning variant's functional equivalence (and, where
  desired, a Layer-1 cost bound).

### 6.4 Interactive "what proof would unlock this speedup?" diagnostics

Extending `--explain-optimizer` ([`owned-native-cli.md`](owned-native-cli.md)):
when the optimizer spots a high-value transformation—hoisting a load out of a
loop, eliminating a guard, narrowing an op, or firing a conditional
superoptimizer certificate—and `M_full(θ)` estimates a substantial win, but
`Known::establish` cannot discharge the side condition $P$, the compiler reports
the **cost-ranked missing obligation**:

```text
note[opt/blocked-by-proof]: loop at swiss_table.hthr:214
  candidate: eliminate probe-bound check & fold mask update
  estimated impact (Zen4): -2.4 cycles/iter (-26% loop body)
  missing fact: empty_count(ctrl) > 0
```

Performance engineering becomes a clean dialogue: the compiler tells you *which*
mathematical fact is worth proving next, ranked by predicted hardware cycles,
rather than forcing you to read disassembly and coax heuristics with fragile
code contortions.

### 6.5 Unified cost & constant-time (side-channel) trace observers

The address-and-branch trace observer needed for `M_cache` and `M_branch` is
structurally identical to the leakage trace observer used for cryptographic
constant-time verification
([`docs/surveys/constant-time-survey.md`](../surveys/constant-time-survey.md)).
On the exact same instrumented `bytes_level` / `x86_64` semantics, one
observer answers *"how many cache lines does this touch?"* while its sibling
answers *"does the sequence of accessed cache lines and taken branches depend on
secret inputs?"*

### 6.6 Side-by-side performance auditing of lifted GCC `.o` files

Heather already lifts real GCC `.o` binaries into `x86_64.hthr` via
`heather lift-obj`
([`verified-drop-in-equivalence-design.md`](verified-drop-in-equivalence-design.md)).
Because `M_full(θ)` and Layer-1 models operate on `x86_64.hthr` programs, the
**exact same performance analyzer** runs on both Heather-compiled `.o` files and
lifted GCC/Clang `.o` files:
- Diff predicted port bottlenecks, critical-path chains, fetch alignment, and
  cache-line touches directly against GCC `-O3` on `memchr8`, `crc32`,
  `levenshtein`, and `strlen`—pinpointing *why* Heather is faster or slower on
  any given loop.
- Eventually state combined drop-in theorems: *"Heather's `memchr8` is
  behaviorally equivalent to glibc's lifted `memchr` **and** has strictly lower
  cost under model `M`."*

---

## 7. Phased implementation roadmap & concrete stepping-stone targets

Each rung delivers standalone value, validates early against real silicon, and
keeps the trust boundary unchanged. Rather than starting with `SwissTable`
(whose triangular probing, SWAR tags, and tombstone invariants compound proof
complexity), we climb from zero-loop straight-line targets to simple loops,
and only then to full hash-table structures.

### Module layout (`lib/native/perf/`)

| Module | Status | Contents |
|---|---|---|
| `perf_trace.hthr` | **Landed (zero axioms)** | Shared `TraceEvent` vocabulary, 64-byte cache-line abstraction (`cache_line64`, `lines_for_access64`) + base-alignment laws, `distinct_count` bounds, set-associative & fully-associative LRU cache automata, **Mattson's LRU inclusion theorem**, working-set zero-capacity-miss exactness, universal cold-miss lower bound, and finite working-set pigeonhole miss cap (`lru_fa_misses_le_universe`). |
| `x86_64_cost.hthr` | **Landed (zero axioms)** | Parametric `CoreProfile` (`θ`: `zen3_profile`, `golden_cove_profile`, `unit_profile`), exact register/flag dependency extraction and µop/port tables over `x86_64::Instruction` and `x86_64_asm::Asm`, discrete-event DAG + port-pressure core model (`M_core(θ)`), composition/monotonicity/crossover lemmas, and first end-to-end straight-line superoptimizer certificates (`cert_lea_scale_add_*`, `cert_eytzinger_branchless_zen3_random`). |
| `eytzinger_cache_proofs.hthr` | **Landed (zero axioms)** | Eytzinger Cache-Line Compression Theorem ($\le d - 2$ distinct cache lines and $\le d - 2$ LRU misses via Mattson) and strict cache-line superiority over classic binary search's top-3 probes (`<= 1 < 3`). |
| `sparse_cache_proofs.hthr` | **Landed (zero axioms)** | Briggs–Torczon `sparse_has` (`0 / <= 1 / <= 2` cache lines and $\le 2$ LRU misses), sharp `sparse_insert` write-reuse bound ($\le 3$ distinct cache lines across 4 memory ops), and 64-ary `BitTree` permanent 9-line working-set theorem ($\le 9$ total LRU misses across arbitrarily many operations). |
| `bytes_level_trace.hthr` | **Landed (zero axioms)** | Logical `BlockLayout` -> flat 64B cache lines (`loc_addr_cache_line64`, `loc_addr_word_single_line`), instrumented `Instr::step_traced` / `Body::run_traced` / `Routine::call_traced` / `run_traced`, exact zero-axiom erasure theorems (`body_run_traced_erases`, `program_run_traced_erases`), and static-to-dynamic memory-op, branch-count, distinct-cache-line, and Mattson LRU miss caps (`body_straight_cache_bounds`, `program_entry_straight_cache_bounds`). |
| `speculative_mlp_proofs.hthr` | **Landed (zero axioms)** | `MemHierarchy` + calibrated Zen 3 hierarchy, exact **Speculative-MLP vs. Branchless Crossover Theorems** (`branchless_wins_below_crossover`, `speculative_mlp_wins_above_crossover`, `prefetched_branchless_restores_dominance`, concrete Zen 3 L1/L2/L3/DRAM flip certificates), MSHR-bounded MLP latency floor monotonicity (`mshr_min_cycles_mono_*`), and 2/3-level LRU inclusion corollaries. |

### Rung 1: Shared `TraceEvent` + Core predictor (`M_core(θ)`) + `perf-obj` diff
- Implement `perf_trace.hthr` and `x86_64_cost.hthr` covering the modeled
  `x86_64::Instruction` and `x86_64_asm::Asm` forms with calibrated starting
  profiles (`zen3_profile`, `golden_cove_profile`).
- Prove foundational Layer-2 lemmas: Mattson's fully-associative LRU inclusion
  theorem (`ways1 <= ways2 → misses(ways2) <= misses(ways1)`), cold-miss
  optimality, DAG monotonicity, and a first end-to-end **x86-64 superoptimizer
  certificate** (proving both `x86_64` semantic equivalence and strict cost
  reduction under `zen3_profile`).
- Add `heather perf-obj` (`heather obj perf`) reusing `lift_obj`'s ELF/x86-64
  decoder so the exact same `M_core(θ)` predictor runs on both Heather-compiled
  `.o`s (`word_scheduling.hthr`, `crc.hthr`, `levenshtein.hthr`, `memchr8`,
  `sparse_has`, `eytzinger_lower_bound`) and lifted GCC `-O3` `.o`s, printing
  critical-path latency, port pressure, spills, branches, and bottleneck class.

### Rung 2: First data-structure cache-line & branch-trace proofs
- **Rung 2a (zero loops — `sparse_has`):** Using `bytes_level_trace.hthr` and
  [`lib/native/data/sparse_native.hthr`](../../lib/native/data/sparse_native.hthr),
  prove that `sparse_has` touches $\le 2$ distinct 64-byte cache lines on any
  input (0 on range miss, $\le 1$ on `idx >= n` miss) and suffers $\le 2$ LRU
  misses in any fully-associative cache with $\ge 2$ lines.
- **Rung 2b (tiny loop — `eytzinger_lower_bound`):** Using
  [`lib/std/data/eytzinger.hthr`](../../lib/std/data/eytzinger.hthr) /
  [`lib/native/data/eytzinger_native.hthr`](../../lib/native/data/eytzinger_native.hthr):
  - Prove the **Eytzinger cache-line compression theorem**: on a 64B-aligned
    `u64` array, all top-3 tree levels (`i ∈ 1..7`, iterations 0–2) fall inside
    a single cache line, bounding any $d$-step traversal to $\le \max(1, d - 2)$
    distinct cache lines (contrast with classic binary search in
    [`sorted_vec.hthr`](../../lib/std/data/sorted_vec.hthr) scattering top-level
    probes across separate lines).
  - Audit and quantify the real codegen gap already spotted in
    `crates/linked/generated/eytzinger_lower_bound.s`: `if v < x { 1 } else { 0 }`
    currently lowers to a data-dependent `jae` branch instead of branchless
    `cmp; setb; shl; add` (or `cmp; adc`), costing an expected ~7.5
    branch-misprediction cycles per step on random keys under Zen 3.

### Rung 3: LLVM priors, `heather obj fit` calibrator & empirical hardware validation
- **Landed (Phase A — LLVM priors + local delta calibrator):**
  - [`scripts/import-llvm-sched`](../../scripts/import-llvm-sched) +
    [`profiles/llvm/`](../../profiles/llvm/) (`zen2`, `zen3`, `zen4`, `skylake`,
    `icelake`, `alderlake`, `sapphire_rapids`, `Apache-2.0 WITH LLVM-exception`)
    loaded dynamically by `heather obj perf --cpu <name>`.
  - `heather obj fit` (`crates/cli/src/perf_fit.rs`): self-contained C99/x86-64
    probe (zero `unsafe` Rust) using `perf_event_open(hw_cpu_cycles+hw_branch_misses)`
    with `RDPRU (APERF)` and `RDTSCP` fallbacks, fitting `p5` physical floors
    across 17 core/cache/branch parameters and writing `--profile-file`-ready JSON.
- **Empirical host calibration & kernel validation (AMD Ryzen 7 5700X, Zen 3):**
  - `heather obj fit --cpu zen3 --out host_zen3.json` recovered exact Zen 3
    timings with `IQR = 0.00–0.20` across 16 of 17 probes (`alu=1`, `lea_simple=1`,
    `lea_complex=2`, `shift=1`, `mul=3`, `div=15` vs LLVM 17, `popcnt=1`,
    `tzcnt=2`, `lzcnt=1`, `bswap=1`, `cmov=1`, `stlf=6` vs LLVM 5, `L1=4`,
    `L2=12`, `L3=45` vs LLVM 46, `DRAM=464` cycles ≈ 99 ns at 4.65 GHz, and
    effective `branch_mispredict_cost=17` vs LLVM's 13-cycle minimum). Even
    under desktop noise (when `load_l1_lat` median spiked to 6.30 / IQR 8.76),
    `p5` still cleanly recovered `4.21 → 4`.
  - Validating Heather's assembled `.s` kernels against GCC `-O3 -march=znver3`
    on real Zen 3 hardware (`PERF_COUNT_HW_CPU_CYCLES` + `PERF_COUNT_HW_BRANCH_MISSES`):

    | Kernel & working set | Heather measured (`p5`) | GCC `-O3` measured (`p5`) | Calibrated Zen 3 prediction & explanation |
    |---|---|---|---|
    | `eytzinger_lower_bound`, L1 (`N = 1023`, 8 KiB) | **182.8 cyc** (`5.86` brmiss) | **98.0 cyc** (`0.00` brmiss) | Predicted **~185 vs ~95 cyc** (within 1–3%): Heather's accidental inner `cmp + jae` branch costs `5.86 × 17 ≈ 100` wasted cycles (1.86× slower). |
    | `eytzinger_lower_bound`, L2 (`N = 16383`, 128 KiB) | **248.5 cyc** (`7.99` brmiss) | **153.8 cyc** (`0.00` brmiss) | `load_l2 (12) < misp (17)`: branchless GCC still wins by 1.62×. |
    | `eytzinger_lower_bound`, L3 (`N = 524287`, 4 MiB) | **466.8 cyc** (`10.53` brmiss) | **523.8 cyc** (`0.00` brmiss) | **Speculative MLP crossover** (`load_l3 (45) > misp (17)`): branchy Heather speculatively overlaps the next level's L3 load on the 50% right guesses, beating branchless GCC by 11% (until software `prefetcht0` is added). |
    | `sparse_has`, L1-hot (`cap = 1024`, 50% hit) | **30.4 cyc** (`0.50` brmiss) | **15.4 cyc** (`0.00` brmiss) | Predicted **~30.5 vs ~15.0 cyc** (within 3%): `0.50 × 17 = 8.5` cyc from the final `jne` + shim spills vs GCC's branchless `sete`. |

- **Landed (Phase B — full `M_full(θ)` simulator, assembly heatmaps, pass-impact waterfall, multi-counter validation & residual fitting):**
  - `heather obj perf --heatmap` / `--heatmap-json` / `--heatmap-html <file.html>` (`crates/cli/src/perf_heatmap.rs`): instruction-level assembly performance heatmap with exact per-block backwards critical-path DAG marking, ANSI 256-color/plain bars, parseable `heather.perf.heatmap.v1` JSON, and a self-contained interactive HTML presentation (supporting side-by-side `--compare` diffs).
  - `heather native owned ... --explain-optimizer[=all|json]` (`crates/cli/src/owned.rs`): scores actual intermediate x86-64 byte stages (`unoptimized` → `loop + word passes` → `replay rules` → `short jumps (final)`) strictly outside certificates, reporting per-stage byte/µop/critical-path/branch-mispredict deltas, top hotspots, and parseable `heather.perf.explain.v1` JSON.
  - `heather obj sim` (`heather sim-obj`, `crates/cli/src/perf_sim.rs`, zero `unsafe` Rust): concrete x86-64 execution + cycle-accurate OoO timing simulator over real ELF64 `.o` files (both Heather `owned fn` and GCC `-O3 -march=znver3`, including BMI2 `shrx`/`shlx`/`sarx`). Models ROB circular retirement, true out-of-order 4096-cycle per-port calendars (`PortCalendar`), zero idioms, MOV elimination, CMP/TEST+Jcc macro-fusion, Store Queue + 16-entry PC-indexed PSF + STLF + 4K aliasing, 3-level set-associative LRU caches (L1D/L2/L3/DRAM) + MSHRs (MLP), 2-level LRU dTLB (L1 64 + L2 2048 with +7c L2 hit latency), PC-indexed hardware stride prefetcher, and a tournament Bimodal/GShare + 64-entry Loop-Exit branch predictor with speculative OoO dispatch & flush recovery.
  - `--validate` links and executes the exact same workload on local hardware via 5 Linux `perf_event_open` counters (`cycles`, `instructions`, `branch-misses`, `L1D-read-misses`, `LLC-read-misses`) and reports per-counter `%` error; `--fit-out <path.json>` runs coordinate-descent multi-counter residual fitting over dynamic parameters (`branch_mispredict_cost`, `load_l2_lat`, `load_l3_lat`, `l1_mshrs`, `prefetch_depth`).
  - **Phase-B Ryzen 7 5700X multi-counter validation (`eytzinger-sweep`, residual loss `19.1% → 12.1%` after fitting `misp=19, L2=12, L3=62, MSHRs=22, prefetch=4`):**
    - `gcc_eytzinger_lower_bound`, L1 (8 KiB): **`85.00` predicted vs `84.53` hardware (`+0.6%`)**, `0.00` vs `0.00` branch misses.
    - `eytzinger_lower_bound`, L2 (128 KiB): **`235.69` predicted vs `237.85` hardware (`-0.9%`)**, `7.98` vs `7.92` branch misses (`+0.8%`), `2.98` vs `3.09` L1D misses (`-3.8%`).
    - `gcc_eytzinger_lower_bound`, L2 (128 KiB): **`140.80` predicted vs `140.67` hardware (`+0.1%`)**, `2.98` vs `3.03` L1D misses (`-1.7%`).
    - `eytzinger_lower_bound` vs GCC, L3 (4 MiB): **`482.56` vs `528.68` predicted (`0.91×`)**, reproducing the real hardware L2→L3 speculative-MLP flip (`451–467` vs `524` idle, `0.89×`) purely from OoO speculative dispatch + MSHRs with zero special-casing (`10.54` vs `10.48` branch misses, `+0.6%`; `9.08` vs `9.34` L1D misses, `-2.7%`).

### Rung 4: Close the loop into the optimizer, superoptimizer & harder DS
- **Landed (Phase A — Model-guided optimizations #1/#2/#3, zero-axiom certificates & Zen 3 hardware validation):**
  1. **Zero-axiom branchless `setcc` lowering (`lib/native/bytes_level/bytes_level_branchless.hthr`):** rewrites post-replay `Branch(cond, Leaf([Compute(Const(64, out, 1))]), Leaf([Compute(Const(64, out, 0))]))` into `Leaf([Compute(Resize(1, 64, out, cond))])` + adjacent-leaf merging (`seq_join`), letting `function_ir_lower.hthr` emit `cmp; mov/xor 0; setb/sete` with zero axioms (`program_branchless_calls_eq`). Runs after `replay` so `Prune`/`PruneBy` still eliminate statically known branches first.
  2. **Zero-overhead System V `.s` shim (`crates/cli/src/owned_image.rs`):** because `Site::Returned` in `x86_64_call_contract.hthr` already proves `Kept(callee_kept(), s.gprs, r.state.gprs)` and `Site::Entering` only reads `Rbp` when `floored` (`lowered.guarded`), unguarded entries with `≤ 6` arg words and no stack arrays emit 0 shim bytes (direct fallthrough into `.L{sym}_entry`), and framed entries save only `rbp` when `guarded`. All 16 `OWNED.tsv` kernels regenerated with kernel-checked `EndToEnd` certificates.
  3. **Zero-spill single-loop SWAR SwissTable probing (`lib/native/data/swiss_native.hthr`):** fused outer triangular group probing and inner SWAR `TZCNT` lane scanning into a single `RDown`-ranked loop (`swiss_flat_get_or`, `swiss_flat_probe_insert`, `swiss_flat_find_slot`) with 0 calls and 0 stack spills inside the hot loop (`69 → 25` critical-path cycles, `54 → 21` total spills, `57 → 37` loop µops).
  4. **Terminal polish (`crates/cli/src/{color,owned,perf_heatmap,perf_obj,perf_fit,perf_sim}.rs`):** `rustc`-inspired restrained palette, aligned tabular metrics, and branchless-tag waterfall reporting across all perf/optimizer CLI views.
  - **Measured Ryzen 7 5700X hardware speedups (all checksums OK, zero-axiom `EndToEnd` certificates):**

    | Kernel & working set | Before | After (#1+#2+#3) | Speedup | Notes |
    |---|---|---|---|---|
    | `eytzinger_lower_bound`, L1 (`N = 1023`) | `172.5 cyc` (`5.79` brmiss) | **`87.2 cyc`** (`0.00` brmiss) | **1.98×** | Within `1.02–1.03×` of GCC `-O3` (`85.2 cyc`); `0` spills (`170 B`, `-50 B`). |
    | `eytzinger_lower_bound`, L2 (`N = 16383`) | `236.3 cyc` | **`144.4 cyc`** (`0.00` brmiss) | **1.64×** | Within `1.02×` of GCC `-O3` (`141.4 cyc`). |
    | `sparse_has`, L1-hot (`cap = 1024`) | `30.7 cyc` (`0.46` brmiss) | **`15.4 cyc`** (`0.00` brmiss) | **1.99×** | Matches GCC `-O3` (`15.4 cyc`); `38 → 19` insns, `0` spills. |
    | `uf_find`, L1-hot (`N = 1024`) | `40.3 cyc` | **`16.5 cyc`** | **2.43×** | `12 → 0` spills from shim removal (`M_full` predicts `15.6 cyc`, `-5.9%`). |
    | `swiss_flat_get_or`, L1/L2 hits (75% load) | `32.9 / 34.5 cyc` | **`20.3 / 21.7 cyc`** | **1.62× / 1.59×** | `0` calls & `0` spills inside probe loop (`673 B`, `-91 B`). |
    | `swiss_flat_get_or`, L1/L2 misses (75% load) | `43.2 / 47.4 cyc` | **`29.1 / 32.4 cyc`** | **1.49× / 1.47×** | Within `1.21×` of GCC `-O3` (`23.9 / 26.7 cyc`). |

- **Landed (Phase A2 — `M_full` calibration & decoder polish, verified `CMOVcc` + `PREFETCHT0`, Option A general passes & staged `post_words` certification):**
  1. **`heather obj sim` (`M_full`) & `obj perf` upgrades (`crates/cli/src/{perf_obj,perf_sim}.rs`):** full `FF /6` (`push m64`), `inc`/`dec`, and `0F 18 /0..3` (`prefetcht0/t1/t2/nta`) decoding (100% coverage across `eytzinger_{lower_bound,has}`, `swiss_flat_{get_or,insert,remove}`, `sparse_has`, `uf_find`), non-faulting L1 MSHR cache prefetch simulation, calibrated PSF/STLF, `call`/`ret`, AGU latency, 128-entry polarity-aware loop predictor, opaque `heather_empty_callee: ret` baseline subtraction in `--validate`, and built-in `--workload swiss:<CAP>` / `swiss-miss:<CAP>`.
  2. **Zero-axiom `CMOVcc` branchless lowering (`lib/native/bytes_level/bytes_level_cmov.hthr`):** lowers value-select branches (`if cond { a } else { b }`, covering register/register, register/imm, and imm/imm arms) directly to 2–4 instruction `cmp/test; mov*; cmovcc` sequences with zero axioms (`swiss_flat_remove` emits two `cmove` sequences; `swiss_flat_insert` emits `cmove`; `Instruction::numbers` tag `28` + `verified.rs` reader wired).
  3. **Zero-axiom `PREFETCHT0` & verified tree-stride prefetching (`x86_64_fetched_code.hthr`, `bytes_level_prefetch.hthr`, `bytes_level_plan.hthr`):** models `PREFETCHT0 [base + index*8]` (`REX 0F 18 /1`, 5 B total non-faulting architectural NOP) and inserts verified `mov tmp, idx; shl tmp, 3; prefetcht0 [base + tmp*8]` ahead of `a[idx]` in `i' = 2*i + step` loops; plus `top_yes` branch-test operand pinning (`bytes_level_plan.hthr`) keeping `eytzinger_has` on the folding rung (`346 B → 276 B`, gaining both fused `cmp/jcc` and `prefetcht0`).
  4. **Option A general compiler passes (zero axioms, all wired into `owned_plans.hthr` / `owned_optimized.hthr` / `owned_explain.hthr`):**
     - `MovRI32` zeroing (`function_ir_lower.hthr`: 6 B `mov r32, 0` replacing 10 B `movabs r64, 0` before `setcc`).
     - Dead loop-output elimination (`bytes_level_loop_dead.hthr`: drops unused `WordKind` `Loop` outputs and matching `Leave` entries with exact `RunsSame`, eliminating 5 dead outputs / 20 dead `mov`s in `swiss_flat_get_or` and 6 dead outputs in `cutsat_solve` routine 48).
     - 64-bit constant reuse (`bytes_level_replay.hthr` + `bytes_level_search.hthr`: reuses constants `> 0xffffffff` via `Move` instead of duplicate 10 B `movabs` loads).
     - Proof-driven bounds-check elimination (`function_ir_rules.hthr`: `ne_zero_within` + `below_and_sub_one`/`below_and_sub_one_left`, discharging `(x & (ng - 1)) < ng` via `PruneBy` to eliminate `swiss_flat_get_or`'s pre-loop `ctrl` bounds check).
     - Staged `replay_core` / `post_words` certificate split (`owned_plans.hthr`, `owned_optimized.hthr`, `crates/cli/src/owned{,/staged}.rs`), certifying all 16/16 `OWNED.tsv` kernels including 68-routine `cutsat_solve` (`21,581 B`) and `cc_solve` (`11,850 B`, down from `13.9 KB`) with zero axioms.
  - **Measured Ryzen 7 5700X hardware validation (`heather obj sim --cpu zen3 --validate`, empty-callee net cycles, all checksums OK):**

    | Kernel & working set | `M_full` pred | Zen 3 `hw_net` | Error | Highlights |
    |---|---|---|---|---|
    | `eytzinger_lower_bound`, L1 (`N = 1023`, 8 KiB) | `84.02 cyc` | **`80.76 cyc`** | `+4.0%` | `190.0` vs `190.0` insns (`0.0%`), `0.00` br_miss. |
    | `eytzinger_lower_bound`, L2 (`N = 16383`, 128 KiB) | `116.07 cyc` | **`122.25 cyc`** | `-5.1%` | **1.13×** vs no-prefetch (`138.14`); `avg_MLP = 2.41`, `12066/12067` useful prefetches. |
    | `eytzinger_lower_bound`, L3 (`N = 524287`, 4 MiB) | `206.34 cyc` | **`204.65 cyc`** | **`+0.8%`** | **2.18×** vs no-prefetch (`445.46`) & **2.56×** vs branchless GCC `-O3` (`523.8`); `avg_MLP = 2.75`, `74518/74518` useful. |
    | `swiss_flat_get_or`, `swiss:1024` (L1 hit) | `33.10 cyc` | **`37.48 cyc`** | `-11.7%` | `572 B` (`-101 B` vs prior opt, `-163 B` / `-22.2%` vs unopt); `101.0 → 93.0` insns/call (`92.8` hw). |
    | `swiss_flat_get_or`, `swiss-miss:1024` (L1 miss) | `27.22 cyc` | **`26.67 cyc`** | **`+2.1%`** | `94.8 → 87.1` insns/call (`86.1` hw), `-1` cond branch (`PruneBy` + dead loop outputs + const reuse). |
    | `swiss_flat_get_or`, `swiss:16384` (L2 hit) | `44.14 cyc` | **`49.32 cyc`** | `-10.5%` | `L1D_miss`: `1.21` vs `1.24` (`-2.1%`). |
    | `swiss_flat_get_or`, `swiss-miss:16384` (L2 miss) | `31.45 cyc` | **`31.95 cyc`** | **`-1.6%`** | `92.1` vs `91.6` insns (`+0.6%`). |
    | `uf_find`, `uf:4096` | `18.45 cyc` | **`18.83 cyc`** | **`-2.0%`** | `92 B`, `0` spills, `35.1` vs `34.9` insns (`+0.7%`). |

- **Landed (Phase B — Broad zero-axiom x86-64/loop optimizations, recursive replay staging, `stree`/`rh` sim, blocked-proof explainer & abductive `bv_decide` superoptimizer):**
  1. **Zero-axiom x86-64 instruction selection & peepholes (`function_ir_lower.hthr`, `bytes_level_lower.hthr`, `bytes_level_plan.hthr`):** `mul_pow2` (power-of-two `Mul` → `SHL` + `LEA` `×3/×5/×9`), `IMUL r, r, imm32`, shift-guard elision, `test r, r` / `xor r, r`, commuted logical/mul idioms, commutative byte-load SIB addressing (`File::indexed_byte_at` fusing `movzx` even when the base lives in `r13`/`rbp`), folded `File::compare`, and $O(1)$ `mul_split_bv`.
  2. **Zero-axiom loop register preservation, multi-fact loop-header invariants, RMW/`rep stos` compatibility & large-constant LICM:**
     - Untouched callee-saved registers and `file.known` facts preserved across `Loop`s (`bytes_level_frame.hthr`, `bytes_level_lower.hthr`, `bytes_level_plan.hthr`), plus full live-variable preservation across nested `Loop`s (`plan_loop_at_used` / `top_loop_smart`) and zero-axiom `seq_join_safe` RMW protection (`bytes_level_branchless.hthr`) + merged/trimmed `rep stosd`/`rep stosq` recognition (`bytes_level_fill.hthr`).
     - Multi-fact loop-header invariant engine (`HeaderFact`: `HEqual`, `HConst`, `HShr`, `HNonZero`, `HBelow` in `bytes_level_replay.hthr`) + strided bounds rules (`shl_below_of_lt_shr`, `shl_add_below_of_lt_shr`, `below_and_sub_one_eq`, `below_and_sub_one_left_eq`, `below_of_le_ne` in `function_ir_rules.hthr`), O(1) non-recursive sticky-fact retention (`facts_kept = 16` + `7` sticky via `add_sticky`), single-pass `preserves_words`/`carried_words` with call-by-name forcing (`with_forced_facts`/`with_forced_ids`), and symmetric recursive `Seq`/`Branch`/`Loop` `BodyLeaves` replay staging (`replay_seq_bl_of`, `replay_branch_bl_of`, `replay_loop_of`, `crates/cli/src/owned{,/staged}.rs`), certifying **all 59/59** linked kernels (`17 EXPORTS.tsv` + `42 OWNED.tsv`, including 68-routine `cutsat_solve` and 42-routine `cc_solve`) cleanly under `--limits dev,cpu=1500` with zero axioms.
     - Zero-axiom large-constant LICM ([`lib/native/bytes_level/bytes_level_licm.hthr`](../../lib/native/bytes_level/bytes_level_licm.hthr), `program_hoist_loop_consts_runs_same`), hoisting 64-bit constants outside signed-32-bit range out of `Loop`s with `ps.len() <= 11` (wired into `owned_plans.hthr`, `owned_optimized.hthr`, `owned_explain.hthr`).
  3. **Rung 4 Phase B perf & synthesis tooling:**
     - `stree:<N>` / `stree-sweep` and `rh:<CAP>` / `rh-miss:<CAP>` workloads in `heather obj sim` (`crates/cli/src/perf_sim.rs`), with matching `--validate` C harnesses (`0.0%–1.4%` instruction-count error on Zen 3 hardware).
     - Cost-ranked **"blocked by missing proof"** opportunities in `heather native owned --explain-optimizer[=all|json]` (`owned_explain.hthr`, `perf_heatmap.rs`, `owned.rs`), threading loop depth `[L{depth}]` through `Body::remaining`, ranking unpruned loop bounds checks and hot rule misses by estimated cycle impact, and emitting structured `blocked_opportunities` JSON.
     - **Abductive `bv_decide` superoptimizer** (`heather obj superopt`, `crates/cli/src/perf_superopt.rs`, zero `unsafe` Rust): bottom-up observational-equivalence CEGIS search scored by `M_core(cpu)` (recognizing scaled `LEA`), `--abduce` precondition lattice discovering strictly cheaper guarded rewrites (e.g., `y != 0 → (x & (y - 1)) < y = True`, `x < 2^61 → (x << 3) >> 3 = x`), emitting `by bv_decide()` Heather theorems and verifying `--verify` with `--deny-axioms`.
  - **Code-size impact across all 59 certified kernels vs. `master` (`8acd6d657`):** **`106,856 B → 98,799 B` (`-8,057 B`, `-7.54%`)**, including `cutsat_solve` (`21,581 → 18,140 B`, `-15.9%`), `cc_solve` (`11,850 → 10,950 B`, `-7.6%`), `lex_numeral` (`2,162 → 1,431 B`, `-33.8%`), `lex_escape_step` (`922 → 639 B`, `-30.7%`), `stree_lower_bound` (`505 → 343 B`, `-32.1%`), `stree_has` (`574 → 415 B`, `-27.7%`), `eytzinger_lower_bound` (`184 → 135 B`, `-26.6%`), `rh_insert` (`1,261 → 1,028 B`, `-18.5%`), `eytzinger_has` (`276 → 227 B`, `-17.8%`), `swiss_flat_remove` (`801 → 707 B`, `-11.7%`), `swiss_flat_get_or` (`572 → 528 B`, `-7.7%`), and `uf_find` (`92 → 80 B`, `-13.0%`).
  - **Measured Ryzen 7 5700X Zen 3 hardware validation vs. `master` (`8acd6d657`, `heather obj sim --cpu zen3 --validate`, empty-callee net cycles, all checksums OK):**

    | Kernel & workload | `master` hw_net | After Phase B hw_net | Speedup | `M_full` pred (insns err) | Highlights |
    |---|---|---|---|---|---|
    | `stree_lower_bound` (`stree:1024`) | `170.72 cyc` (`3.38` brmiss) | **`76.38 cyc`** (`0.57` brmiss) | **2.24×** | `68.01 cyc` (`+0.6%`) | `368.3 → 254.9` insns (`-30.8%`), `-83.1%` br_miss; `M_full` predicted `2.67×` (`181.89 → 68.01`). |
    | `swiss_flat_get_or` (`swiss:1024`) | `48.55 cyc` | **`39.27 cyc`** | **1.24×** | `34.08 cyc` (`+0.5%`) | Inner `ctrl.nth(g)` bounds check pruned via `HNonZero`/`HEqual` + `below_and_sub_one_eq`. |
    | `uf_find` (`uf:4096`) | `51.26 cyc` | **`42.45 cyc`** | **1.21×** | `35.16 cyc` (`+1.4%`) | `92 → 80 B` (`-13.0%`), folded `test`/`xor` idioms. |
    | `eytzinger_lower_bound` (`eytzinger:1023`) | `81.25 cyc` | **`75.59 cyc`** | **1.07×** | `90.05 cyc` (`+0.0%`) | `190.0 → 174.0` insns (`-8.4%`), `0.00` br_miss, `184 → 135 B`. |
    | `rh_get_or` (`rh:1024`) | `57.97 cyc` | **`54.26 cyc`** | **1.07×** | `31.78 cyc` (`+0.9%`) | `93.0 → 84.3` insns (`-9.4%`), `359 → 336 B`. |
    | `eytzinger_has` (`eytzinger:1023`) | `88.95 cyc` | **`86.13 cyc`** | **1.03×** | `98.44 cyc` (`+0.0%`) | `211.0 → 198.0` insns (`-6.2%`), `0.00` br_miss, `276 → 227 B`. |
    | `sparse_has` (`sparse:1024`) | `6.78 cyc` | **`6.24 cyc`** | **1.09×** | `12.04 cyc` (`+0.0%`) | `15.0` insns, `0.00` br_miss, `63 → 54 B`. |

- **Next (Rung 4 Phase C):**
  - Plug `M_full(θ)` into the untrusted `bytes_level` searcher
    (`bytes_level_search.hthr`) and scheduling so move selection, inlining, loop
    versioning, and branch-vs-`CMOV` decisions optimize fitted predicted cycles
    rather than ad-hoc instruction counts.
  - Auto-mine hot straight-line leaves from `--explain-optimizer` into `heather obj superopt --abduce --verify`, emitting registered `rule theorem` certificates directly into `function_ir_rules.hthr`.
  - Scale cache-line and dominance proofs up the data-structure ladder:
    [`fenwick.hthr`](../../lib/std/data/fenwick.hthr) (`popcount` touch bound),
    [`robin_hood.hthr`](../../lib/std/data/robin_hood.hthr) (contiguous linear
    cache-line scan), [`static_btree.hthr`](../../lib/std/data/static_btree.hthr)
    ($\le \lceil \log_9 N \rceil$ cache lines), and
    [`swiss_table.hthr`](../../lib/std/data/swiss_table.hthr) ($\le 1$ control
    line + 1 key/value line on first-group hit, plus termination-guard elimination
    via `empty_count > 0`).

---

## 8. Open design questions

1. **Where should `M_full(θ)` live first—Heather (`owned fn` compiled natively)
   or Rust?** Writing the canonical reference definition in Heather lets us
   prove Layer-2 bridging lemmas against the exact same code and dogfood
   `owned fn` on a real simulator; a fast Rust mirror (differential-tested
   against Heather, just like `crates/run`) could be used only if trace-fitting
   throughput demands it before Heather-compiled `M_full` is fast enough.
2. **Concrete vs. symbolic traces for data-structure proofs:** `M_full(θ)` runs
   effortlessly on concrete traces, while universal data-structure theorems need
   symbolic address expressions (base pointer alignment + offsets). Designing
   the address-abstraction layer (e.g., cache-line equivalence modulo 64-byte
   alignment of arena/slice bases) cleanly in Stage 0 will make Layer-1 cache
   proofs dramatically smoother.
3. **Counter availability across environments:** Cloud/sandboxed boxes often
   block `perf_event_open` / `RDPMC` (as noted in
   [`docs/surveys/data-oriented-survey.md`](../surveys/data-oriented-survey.md)
   §0). The fitting harness should support full hardware counters on bare-metal
   dev machines, while falling back cleanly to `RDTSC`/wall-clock + `callgrind`
   (`scripts/race` counts instructions by single steps there) on restricted machines.
4. **Statistical vs. deterministic workloads for branch & cache modeling:**
   Worst-case theorems (`∀ x`) are great for safety/WCET and structural
   dominance, while branch-vs-`CMOV` and hash-table probe costs depend on input
   distributions (random vs. skewed keys, hit vs. miss ratio). Representing a
   workload explicitly as a small distribution/parameter record alongside `θ`
   keeps both worst-case and expected-case claims sharp and honest.
