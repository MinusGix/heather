# Performance Waves A–D Blueprints & Session Handoff

Branch: `perf/100x-wave-a` (branched from `master` at `1ab363b1`).

This folder preserves the verbatim research blueprints produced by the Wave A–B architecture subagents and the live `scripts/perf why` traces collected on `master` (`1ab363b1`), so a fresh session can execute immediately without re-running exploration.

## Roadmap & Baseline

- High-level 4-pillar 100×–1000× architecture and Waves A–D plan: [../performance-architecture.md#10-path-to-100-1000-four-pillar-data-design-architecture-waves-ad](../performance-architecture.md)
- Active work card, rules, and measurement history: [../../work/checker-scale-and-speed.md](../../work/checker-scale-and-speed.md)
- Baseline cold profile on `master` (`1ab363b1`): `372.52 s` worker CPU / `96.34 s` wall / `37.55 s` longest chain / `~408 ms` warm (`1,877` files, `59,821` decls + `70` tests; saved locally when built at `target/master-merged-profile.json`, reproducible via `scripts/perf check`).

## Wave A measurements

The [work card](../../work/checker-scale-and-speed.md#evidence) records the revisions, test coverage and regressions. These examples measure individual changes. They use different inputs, so their savings cannot be added.

| Area | Example | Before | After |
| --- | --- | ---: | ---: |
| A1 [ground](../../issues/ground-shared-sums.md) | 22 shared doublings, elaborator steps | 75,517,911 | 4,159 |
| A2 [word arithmetic](../../work/checker-scale-and-speed.md#costs-of-checking-bit-vectors) | Three lane proofs including the new lemma, fast-kernel steps | 24,558,178 | 30,323 |
| A3 [loops](../../work/checker-scale-and-speed.md#sharing-in-arithmetic-and-open-terms) | 64 state variables, elaborator steps | 662,367 | 387,059 |
| A4 [match reduction](../../work/checker-scale-and-speed.md#choosing-an-arm-before-comparing-applications) | Two system entry proofs, same wire input, fast-kernel steps | 11,148,002 | 11,704 |

The [cold library check during the lane changes](../../work/checker-scale-and-speed.md#cold-check-during-the-lane-changes) took 11.8% fewer elaborator steps and 29.7% fewer kernel steps than `f51f8db12`. All 1,877 files checked. The number of declarations near the step limit fell from seven to zero. Run the before and after binaries on the same idle machine to compare elapsed time.

For a change to the checker, start with the [focused tests and benchmarks](../../work/checker-scale-and-speed.md#resume). `scripts/test --library` includes the library check. The full `scripts/test` also compiles and runs programs, checks their proofs and exercises the editor. [Test costs on the cloud host](../../issues/native-test-build-cost.md) explain why the full run takes much longer.

## Blueprints

The blueprints and traces below describe the starting point. The [trust table](../trust-base.md) records the changes to the fast kernel and the checks on their assumptions.

1. **Wave A1 — `tactic:ground` non-step loops (`27.94 s` → `~4–7 s`)**
   - [wave-a1-ground-blueprint.md](wave-a1-ground-blueprint.md)
   - Concrete line-numbered plan: eliminate discarded `Printer::meanings()` inside `aside()` on postponed `report_goal`/`Ground::fail()`, lazy eta record projections, trail-based union-find + watch-list propagation, head-indexed rule matching, and 3 new `scale.rs` microbenchmarks.
2. **Wave A3 — `elab:lift`, `decreases` (`QUAD`), `while` loops, and top 6 `[NEAR-GAS!]` cliffs**
   - [wave-a3-lift-decreases-neargas-blueprint.md](wave-a3-lift-decreases-neargas-blueprint.md)
   - Concrete line-numbered plan: `Node::flags: u8` (keeping `size_of::<Node>() == 32`), module-persistent `ConstLiftInfo` + `lift_summary`, hoisted `congr` in `decreases/walk.rs`, direct `Pair` + single-pass `instantiate` in `loops.rs`, and 5 surgical fixes for `Native::product64`, `begins_system_below`, `cipher_by`, `Sees::copied`, `halves_right`, and `step_op_sound`.
3. **Wave A4 (`vm.rs` open-term / hot loops) & Wave B (Shared Immutable `World` Slab + `warm.manifest`)**
   - [wave-a4-vm-and-wave-b-world-slab-blueprint.md](wave-a4-vm-and-wave-b-world-slab-blueprint.md)
   - Concrete line-numbered plan for `crates/k1-arena/src/vm.rs` open-term evaluation (including fixing the `bv_decide` under-binder VM bypass), `warm.manifest` (`408 ms` → `10–20 ms`), and `GlobalId` shared immutable `CheckedSlab` + `ElabSlab` (`81.3 s` → `~8–12 s`).

## Wave A2 (`bv_decide`) Starting Pointers

The [certificate design](../tactics/bv-decide-design.md) explains how the solver shares intermediate clauses and how the kernel checks each hint. The [width sweep](../../issues/bv-decide-literal-cost.md) compares kernel steps on the same proofs. The traces below predate these changes.

- Key files:
  - `lib/std/tactic/bv_decide.hthr`
  - `lib/std/tactic/bv/clause.hthr`
  - `crates/sat/src/circuit/share.rs`
  - `crates/elab-v2-arena/src/tactics/bv.rs`
  - `crates/elab-v2-arena/src/tactics/bv/read.rs`
  - `crates/elab-v2-arena/src/tactics/bv/certificate.rs`
  - `issues/bv-decide-literal-cost.md`
- Key live findings already established:
  - In `scripts/perf why` on `Native::bytes_sum` below (`2.85 s`), `BvDecide::find` takes **50% of all reductions** (`3.8M / 7.7M`) and `BitVec::zip_with` takes **19%** (`1.5M / 7.7M`).
  - Per [wave-a4-vm-and-wave-b-world-slab-blueprint.md](wave-a4-vm-and-wave-b-world-slab-blueprint.md), `bv_decide` kernel proof checks often run under binders (open terms) and currently bypass `k1-arena`'s `vm.rs` bytecode evaluator, falling back to slow tree-walking WHNF. Enabling open-term VM execution in Wave A4 directly accelerates `bv_decide` kernel verification alongside any `BvDecide::find` / `BitVec::zip_with` data-structure improvements.

## Live `scripts/perf why` Traces (`master` @ `1ab363b1`)

Captured verbatim from:
- `scripts/perf why lib/std/data/rb_tree/delete.hthr`
- `scripts/perf why lib/std/native/word_arith.hthr`
- `scripts/perf why lib/std/native/bytes.hthr`
- `scripts/perf why lib/std/compiler/bytecode/verify/push_twice.hthr`

```text
Native::Owning::Outline::step_right  lib/native/owning/proofs/operations_drawn.hthr:440
2183 ms. The elaborator took 990k steps, the kernel 51k.
Thrown away: 2024 ms (93%) in 52 parts that failed or were undone.
The kernel was asked 4 questions, 0 of them again, which took 0 ms (0%).

     time            own  steps kernel
 2182.8ms  100%    0.0ms   990k    51k  declaration
 2182.8ms  100%    0.3ms   990k    51k    elaborate the whole declaration
 2178.9ms  100%    1.8ms   990k   4282      445: match o { owning(o) => place_step_right(S, sh, o, far, covers, ns, vs…
   97.0ms    4%    0.0ms    36k      0        450: words_right(S, sh, _, by ground, by ground, ns, vs, args, x, step, e)
   91.4ms    4%    0.0ms    41k      0        450: words_right(S, sh, _, by ground, by ground, ns, vs, args, x, step, e)
   90.6ms    4%    0.0ms   6024      0        450: words_right(S, sh, _, by ground, by ground, ns, vs, args, x, step, e)
 1898.1ms   87%                               27 smaller parts

Definitions that the kernel opened. The time and steps are those until it opened the next one.
     time         steps   times
    0.6ms   21%     17k      83  Native::takes  (declarations 99%, questions 1%)
    0.4ms   15%    1984       5  Native::Owning::Outline::place_step  (questions 63%, declarations 37%)
    0.4ms   14%    7072      36  Native::gives  (declarations 98%, questions 2%)
    0.2ms    8%     281       1  Native::compute  (declarations)
    0.2ms    8%    5271      19  Native::lanes_give  (declarations)
    0.1ms    5%    2889      16  Native::two  (declarations)
    0.1ms    5%    1985      30  Native::Owning::Outline::step_of  (declarations 63%, questions 37%)
    0.1ms    3%    2152      46  Native::Owning::Numeric  (declarations)
    0.1ms    3%    3589      56  Native::Owning::Outline::if_none  (declarations 78%, questions 22%)
    0.1ms    2%     834       2  Native::Owning::Fine  (declarations)
    0.1ms    2%     306       1  Void  (declarations)
    0.1ms    2%       3       1  pow  (questions)
    0.1ms    2%     409       1  Native::Fine  (declarations)
    0.0ms    2%     560       2  Native::Owning::compute  (declarations)
    0.0ms    1%     459       2  Native::Owning::Outline::CoveredHere  (declarations)

1 other threads worked on it too, for 0 ms together.
=== product64 ===
Native::product64  lib/native/machine/facts.hthr:214
1337 ms. The elaborator took 17.9M steps, the kernel 4.0M.
Thrown away: 752 ms (56%) in 136 parts that failed or were undone.
The kernel was asked 1069 questions, 98 of them again, which took 7 ms (1%).

     time            own  steps kernel
 1337.2ms  100%    0.0ms  17.9M   4.0M  declaration
  746.9ms   56%    0.6ms  10.0M   2.0M    elaborate the whole declaration — FAILED: fuel
  743.3ms   56%  507.6ms  10.0M   2.0M      218: mul_low(64, 128, by omega, _, _) — FAILED
   43.5ms    3%   29.2ms   500k    85k        attempt — FAILED
   17.6ms    1%    0.0ms   250k   6181        attempt — FAILED
   17.5ms    1%    0.0ms   250k   2537        attempt — FAILED
  157.2ms   12%                               1042 smaller parts
  590.3ms   44%    0.0ms   7.9M   2.0M    elab retry_forward
  590.3ms   44%    0.6ms   7.9M   2.0M      elaborate the whole declaration
  560.0ms   42%  420.0ms   7.7M   1.7M        attempt
  140.0ms   10%                                 1048 smaller parts

Definitions that the kernel opened. The time and steps are those until it opened the next one.
     time         steps   times
   44.7ms   31%    465k    3061  Bits  (questions 100%, declarations 0%)
   26.2ms   18%    635k    1800  Nat::of_bit  (questions 100%, declarations 0%)
   15.6ms   11%    376k    1915  BitVec::to_nat  (questions 100%, declarations 0%)
   14.2ms   10%    883k   88275  BitVec::high_bits  (questions)
   11.4ms    8%    109k    3511  #1120 made by a tactic: *  (questions 97%, declarations 3%)
   10.1ms    7%    370k   89982  BitVec::digit  (questions)
    7.2ms    5%     46k    1369  Size::bits  (questions 99%, declarations 1%)
    3.0ms    2%     80k    1639  Nat::le_bool  (declarations 62%, questions 38%)
    3.0ms    2%     43k     864  BitVec::get_or_zero  (questions 99%, declarations 1%)
    1.1ms    1%     34k    2383  #1119 made by a tactic: +  (questions 51%, declarations 49%)
    0.8ms    1%     41k    2663  Bool::select  (declarations 60%, questions 40%)
    0.7ms    1%     13k     870  BitVec::tabulate  (questions 83%, declarations 17%)
    0.6ms    0%    9494     864  BitVec::bit_at  (questions 100%, declarations 0%)
    0.5ms    0%     20k     874  Sign::extend  (questions 99%, declarations 1%)
    0.5ms    0%     25k     855  BitVec::zip_with  (declarations)

2 other threads worked on it too, for 0 ms together.
=== bytes_sum ===
Native::bytes_sum  lib/native/machine/ones.hthr:59
2327 ms. The elaborator took 674k steps, the kernel 50.0M.
Thrown away: 0 ms (0%) in 0 parts that failed or were undone.

     time            own  steps kernel
 2327.3ms  100%    0.0ms   674k  50.0M  declaration
 2327.3ms  100%    0.4ms   674k  50.0M    elaborate the whole declaration
  145.6ms    6%  145.6ms   673k      0      tactic bv_decide
 2140.1ms   92% 2140.1ms      0      0      kernel declarations

Definitions that the kernel opened. The time and steps are those until it opened the next one.
     time         steps   times
 1058.5ms   50%   18.2M   25281  BvDecide::find  (declarations)
  392.0ms   19%   17.5M  102151  BitVec::zip_with  (declarations)
  119.6ms    6%    1.0M    9932  Nat::le_bool  (declarations)
  102.6ms    5%    1.7M    4680  BitVec::get_or_zero  (declarations)
   48.1ms    2%    2.3M    6290  BitVec::of_nat  (declarations)
   45.9ms    2%    610k   67735  BitVec::bor  (declarations)
   40.2ms    2%    1.1M   34415  BvDecide::source_clause  (declarations)
   35.9ms    2%    600k   40686  Nat::eq_bool  (declarations)
   25.5ms    1%    369k   30767  BvDecide::propagate  (declarations)
   24.5ms    1%    241k   34415  BvDecide::covered  (declarations)
   22.9ms    1%    958k    7366  #1119 made by a tactic: +  (declarations)
   21.8ms    1%    418k    3648  BvDecide::follow  (declarations)
   21.6ms    1%    554k   30767  BvDecide::propagate_if  (declarations)
   18.5ms    1%    403k    3647  BvDecide::then_more  (declarations)
   12.6ms    1%    290k    7176  BvDecide::source  (declarations)

3 other threads worked on it too, for 1 ms together.
=== push_twice::native ===
push_twice::native  lib/native/examples/squares_in_room.hthr:21
1183 ms. The elaborator took 1.4M steps, the kernel 4.0M.
Thrown away: 0 ms (0%) in 3 parts that failed or were undone.
The kernel was asked 5 questions, 0 of them again, which took 0 ms (0%).

     time            own  steps kernel
 1182.8ms  100%    0.0ms   1.4M   4.0M  declaration
 1182.8ms  100%    0.4ms   1.4M   4.0M    elaborate the whole declaration
  234.6ms   20%  176.9ms   1.4M    416      tactic read
  924.2ms   78%  924.2ms      0      0      kernel declarations

Definitions that the kernel opened. The time and steps are those until it opened the next one.
     time         steps   times
  230.7ms   25%    872k     539  #596 made by a tactic: <=  (declarations)
  145.2ms   16%    655k    1333  #598 made by a tactic: <  (declarations)
  111.4ms   12%    310k     452  BitVec::to_nat  (declarations)
   80.4ms    9%    374k     332  Nat::le_decide  (declarations)
   54.7ms    6%    272k    1599  #559 made by a tactic: +  (declarations)
   52.3ms    6%    157k      81  Slots::set  (declarations)
   40.2ms    4%    208k     504  u64  (declarations)
   27.9ms    3%     21k     110  Native::two  (declarations)
   24.1ms    3%     98k     254  List::get  (declarations)
   23.7ms    3%    157k    1354  HList  (declarations)
   20.7ms    2%    112k      99  List::update  (declarations)
   12.7ms    1%     92k     349  Slots::look  (declarations)
   12.4ms    1%     75k     152  BitVec::unsigned_le  (declarations)
   10.8ms    1%     75k    1207  Nat::le_bool  (declarations)
    6.6ms    1%     48k     217  Nat::eq_bool  (declarations)
```
