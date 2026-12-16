# Benchmarking the code the compiler emits

The other harnesses measure the compiler (`docs/infrastructure/benchmarking.md`,
`docs/infrastructure/frontend-benchmarking.md`, `docs/infrastructure/cloud-benchmarks.md`). This one
measures what it *produces*: how fast linked Heather runs, against Rust
references for the same work, and what compiling it costs. The SHA-256 of
`lib/native/crypto/` is the standard case, because it is a whole program
with a proof of agreement with its specification
(`lib/native/crypto/sha256_stream_agreement.hthr`) and a well-known best
answer; the linked scanner rides along. The compiled `owned fn` data
structures (union-find today) are measured over several workloads each
against Rust baselines ([Data structures](#data-structures)). Owning issue:
`issues/linked-sha256-speed.md`.

## Running it

For the [Levenshtein and CRC32 comparison](#levenshtein-and-crc32)
against C and system zlib, run `scripts/bench-native --kernels`.
The linked benchmark modes run separately.

```
scripts/bench-native                 # measure the linked suite and print the table
scripts/bench-native --check         # compare against the snapshot
scripts/bench-native --save          # record a new snapshot
scripts/bench-native --quick --no-compile   # iterate: shapes, a minute
scripts/bench-native --no-count      # skip callgrind
scripts/bench-native --data-structures      # only the data structures (a minute or two)
scripts/bench-native --ds uf/mixed --quick  # one structure or workload: seconds
```

Always through the script, never `cargo bench`: it builds the bench at both
profiles and the release compiler first, then runs everything under the
caps (`ulimit -v`, `-t`, `-c 0`). The bench is
`crates/linked/benches/native/` (`harness = false`); the script drives its
three modes (`time`, `count`, `report`), and the binary's header says what
each does. The opt-level 0 build is the `bench-o0` profile (root
`Cargo.toml`): the dev profile with `heather-linked` unoptimized again, since
the dev profile builds that crate at opt-level 3 for its tests, and a
profile of its own so it never clobbers the dev profile's artifacts. A full run is dominated by the cold compiles: each SHA-256
export is compiled from an empty image store, which takes minutes. `--quick`
compiles only `sha256_compress`.

## Levenshtein and CRC32

Run `scripts/bench-native --kernels` on Linux x86-64 with POPCNT, a C11
compiler, zlib development files and Python 3.8 or newer. For a smoke test
append `--quick`. To reduce migration noise, prefix the command with
`taskset -c N` for an available CPU. Use `CC` or `HEATHER` to select a
compiler. By default the [driver](../../perf/bench/kernels/run.sh) builds
the release CLI and compiles the C peers with `cc -O3 -mpopcnt`.

This mode compiles the [owned examples](../../examples/owned-native/README.md)
directly, including certification, in default and `--no-optimize` modes.
The latter skips the bytes-level optimizer. Both still use the same native
lowering. The single-row Heather comparison uses default optimization.
Compilation, input generation and correctness checks are outside the timer.
The measurements include the System V call boundary. Byte counts cover
the certified routines and exclude the shim and start code.

### Reading the comparison

Each row gives median nanoseconds per call. Lower is faster. The ratio
divides the unoptimized time by the optimized one. A value above one
favors optimization. When the certified bytes match, the report says
`same`. Even identical routines can differ in timing through alignment,
scheduling and other noise.

| Workload | What one call includes | What to compare |
|---|---|---|
| Distance | Global byte distance for one of 128 independent pattern/text pairs. Myers builds its masks each time. Dimensions are pattern × text bytes. | C Myers uses the original equations. C carry spells out the optimized recurrence. Compare each with its one-row Wagner–Fischer version for algorithm choice. Empty text exposes setup. |
| Scan | One pattern shared by 128 texts. Each implementation prepares its own table before timing. H rebuild repeats setup for each text. | Compare H rebuild with Heather on the same inputs. C scan, C keep and C carry accept short tables. They use the direct equations, the complemented mask and the fully optimized equations respectively. C fixed assumes all 256 entries exist, as in the [specialization experiment](../../examples/owned-native/levenshtein_specialize.hthr). |
| CRC32 | Seeded CRC-32/ISO-HDLC. Heather, no-opt and C table create the 256-word table every call. Reuse variants prepare it once and include both CRC inversions on every call. | Compare table construction and reuse separately. System zlib's `crc32_z` is a production comparison with its own algorithms and setup policy. |

The [C peers](../../perf/bench/kernels/reference.c) compile separately
from the [timing loop](../../perf/bench/kernels/bench.c), without LTO.
The driver checks every input against one-row dynamic programming or
bit-at-a-time CRC32, then checks each timed batch's sum. Levenshtein
uses deterministic draws over 26 byte values. CRC32 uses arbitrary bytes,
zero and nonzero seeds, and up to 128 inputs totaling at most 1 MiB.
Inputs repeat in memory. These are warm microbenchmarks.

Each method warms up and doubles its batch until it takes at least 4 ms.
Three rotations give each method every slot three times, for 18 samples
per distance result and 21 per scan or CRC32 result. Quick mode uses one
rotation and a 0.2 ms target. Use full runs for comparisons. Inspect the
middle 50% of samples before interpreting small differences and repeat
on the same machine when the distributions overlap.

### Results and follow-up

Each run replaces the local outputs in `target/bench-native/kernels/`.
Open `report.html` for expandable charts with quartiles. It is a
self-contained file. `report.txt`, `environment.txt`, `summary.tsv` and
`samples.tsv` hold the terminal table, machine details, quartiles and
raw batches. The assembly, certificates and binary stay beside them.
Use `objdump -d -M intel target/bench-native/kernels/bench` to inspect
both implementations.

The [original run](../../perf/bench/kernels/cloud.tsv) and the
[bulk fill run](../../perf/bench/kernels/cloud-stos.tsv) used the same
EPYC core, GCC and flags. Both Heather columns use optimization. The C
column comes from the second run and uses Myers or table-based CRC32
with setup included. All times are medians in ns/call.

| Input | Heather before | Heather with bulk fill | C |
|---|---:|---:|---:|
| Distance 0×0 | 120.2 | 29.6 | 22.6 |
| Distance 8×8 | 145.0 | 58.5 | 47.9 |
| Distance 64×64 | 415.3 | 318.3 | 272.1 |
| Distance 64×512 | 1980.2 | 1821.5 | 1777.6 |
| CRC32 0 B | 1741.6 | 1754.9 | 1661.4 |
| CRC32 64 B | 1839.9 | 1747.6 | 1570.9 |

[Verified bulk fill](optimizer-design.md#124-lowering-a-counted-fill)
saves about 90 ns on an empty pair, which isolates setup. The certified
`distance` body shrank from 627 to 603 bytes and `crc32` from 810 to 785.
Comparing all 13 Heather symbols in the two binaries found changes only
in optimized `distance`, `row_distance` and `crc32`. Every unoptimized
symbol and the prepared scan and CRC update were byte-identical.

As a cross-check, running the saved binaries in old, new, new, old
order gave 8×8 medians of 144, 61, 62 and 152 ns. The 64 B CRC medians
were 1800, 1704, 1736 and 1771 ns. The CRC difference is small relative
to variation in the C control, and even the empty CRC timings overlap
across runs. This mode has no regression threshold and leaves the linked
benchmark snapshot alone.

Two follow-ups from this run are worth tracking.

* With the original recurrence, C scan and C fixed later took 1715 and
  1708 ns at 64 × 512. Their middle 50% ranges overlap. Measure the
  guard again on the [shorter recurrence](#shortening-the-levenshtein-recurrence)
  before prioritizing specialization.
* For 64 B, reusing the CRC table brought Heather down to 150 ns,
  versus 111 ns for zlib. At 64 KiB even the prepared table walk takes
  about ten times as long as zlib. Investigate processing several bytes
  per step and combining independent CRCs over the same polynomial.

### Fusing the mask table guards

The [registered pass](optimizer-design.md#126-registered-loop-passes)
changes the code that builds a pattern's masks. On an in-range byte the
compiled loop loses one comparison, its conditional jump, a jump to the
old join and a repeated left shift. The certified body shrank from 96 to
88 bytes for `masks` and from 603 to 595 for `distance`. The other 11
assembly files were identical, including standalone `scan` and all CRCs.

For a [direct comparison](../../perf/bench/kernels/cloud-guards.tsv),
run the kernel driver with **both** Heather distance methods optimized.
Save `opt_distance.s` from `2a6248a35`, rename its symbol to
`plain_distance`, and link it in place of `plain_distance.s` in the
`6d830971a` build. The usual no-opt slot then measures the previous
optimized version. Guard fusion is now standard, so removing an example
import no longer disables it. These are median ns per call over three
rotations on core 2 of the same EPYC.

| Pattern × text | Separate guards | Fused | C Myers |
|---|---:|---:|---:|
| 0×0 | 32.0 | 32.6 | 25.0 |
| 64×0 | 100.6 | 84.7 | 49.8 |
| 8×8 | 58.7 | 58.1 | 48.9 |
| 16×32 | 145.4 | 143.8 | 130.6 |
| 64×64 | 302.6 | 289.6 | 261.3 |
| 64×512 | 1798.6 | 1775.0 | 1738.7 |

Setup for a 64-byte pattern fell by about 16%. At 64×64 the middle
halves of samples were 301.9–304.2 and 287.0–295.3 ns. At 64×512
they overlap. Prepared scans skip the changed code altogether.

**Compiler cost.** Checking the generated certificates with release
`heather check --review --timings` and inspecting `scripts/timings`
with `--columns steps` gave these evaluator counts. Each `_placed`
theorem checks placement and replay of a literal plan.

| Theorem | Separate guards | Fused pass enabled |
|---|---:|---:|
| `levenshtein_masks_placed` | 62,881 | 92,515 |
| `levenshtein_masks_placed_spec` | 63,150 | 92,778 |
| `levenshtein_scan_placed` | 125,184 | 125,381 |
| `levenshtein_scan_placed_spec` | 125,405 | 125,596 |

The [two branch-count probes](../../examples/owned-native/levenshtein_specialize.hthr)
include plan search as well. Checking `separate_guards` took 590,994
steps and `fused_guards` took 698,364. These counts cover only the
named proofs. A missed match is cheap here. On a
hit, fusion visits each path to establish the second bit and replay
visits the combined instructions again.

### Reading the generated assembly

Open **Compare Heather and C assembly** in `report.html`. If GNU
`objdump` is available, the report shows both sides of each comparison
from the same executable, including Heather's System V entry shims.
To inspect just the prepared scan in a terminal, run

```sh
for name in opt_scan c_scan c_scan_fixed; do
    objdump -d -M intel --no-show-raw-insn --disassemble="$name" target/bench-native/kernels/bench
done
```

Comparing `545c052b5` and `ae6155631` with GCC 14.2 and
`-O3 -mpopcnt`, these are counts along
one successful, in-range iteration. Follow the loop back to its head,
counting branches and skipping the out-of-range path. Exclude setup,
exit and alignment padding. A memory operation may do several things
in one instruction. These counts alone cannot predict throughput.

| Loop | Heather before | Heather after | C with length argument | C with known 256 entries |
|---|---:|---:|---:|---:|
| Pattern byte in `masks` | 18 | 16 | 9 | 7 inside `c_distance` |
| Text byte in `scan` | 36 | 30 | 26 | 25 in `c_scan_fixed` |
| Input byte in `crc_update` | 24 | 18 | 10 | 9 inside `c_crc32` |

Certified code shrank from 595 to 541 bytes for `distance`, 301 to
251 for `scan`, 98 to 82 for `crc_update` and 785 to 651 for `crc32`. Both optimizer modes
use the new x86 instruction selection. In particular, `--no-optimize`
produced the same scan bytes at that revision. Use the earlier revision to measure
the change to lowering.

**Scan.** Heather uses R10 as the index, RDX as the text base and RDI
as the mask table. Here is the lookup part of `opt_scan`, with branch
targets named.

```asm
lea    r11, [rdx+r10*1]
movzx  r11, BYTE PTR [r11]
cmp    r11, rsi
jae    miss
mov    r11, QWORD PTR [rdi+r11*8]
jmp    step
miss:
mov    r11d, 0
step:
```

GCC's general `c_scan` advances a pointer and uses scaled addressing.
Its in-range path falls straight into the Myers step.

```asm
movzx  eax, BYTE PTR [rdx]
cmp    rax, r9
jae    miss
mov    rbx, QWORD PTR [rdi+rax*8]
```

With the table size fixed, `c_scan_fixed` starts each iteration with

```asm
movzx  eax, BYTE PTR [rdx]
add    rdx, 1
mov    rdi, QWORD PTR [r10+rax*8]
```

[Specialization](optimizer-design.md#from-a-local-certificate-to-a-specialized-call)
can justify eliminating the guard. The new indexed load works even
with the generic guard in place. It requires the original base and
index to be available at the load, a checked scale of eight and a
64-bit read. The text byte still takes a separate address calculation.
Both recurrences stay in registers and use `not` twice. Heather emits
`shl r9, 1` and `or r9, 1` where GCC uses `lea rdi, [rdi+rdi+1]`.

**Setup.** Both versions of `distance` use `rep stosq`. Heather's
certified caller saves six registers around the fill and five around
`masks`, with matching reloads. That's 22 stack accesses before the
scan. GCC inlines all three helpers. In the mask loop, Heather shares
the bounds check and shift but forms the address twice. GCC updates the
slot directly with `or QWORD PTR [rdx+rax*8], rsi`. Combining that
load and store requires evidence about the address and intervening
memory effects. C's `UINT64_C(1) << i` relies on the benchmark
pattern bound. Heather's rolling bit has defined behavior even past bit 63.

**CRC32.** A [standard rule](../../lib/native/function_ir/function_ir_rules.hthr)
removes a narrowing and widening under a mask that fits the narrower
width. The selector uses the immediate directly. The in-range path
through `opt_crc_update` now includes

```asm
xor    r10, r8
and    r10, 0xff
shr    r8, 8
mov    r11d, r8d
cmp    r10, rsi
jae    miss
lea    r10, [rdi+r10*4]
mov    r10d, DWORD PTR [r10]
jmp    step
```

At `step`, Heather XORs the loaded word into R11 and copies its low
half into R10D. GCC's `c_crc_update` extracts the low byte with
`movzx esi, sil` and uses `xor eax, DWORD PTR [rdi+rsi*4]`.
A checked 32-bit indexed load would remove the separate LEA.
Combining the read with XOR would also need a proof of the arithmetic
and flag effects. GCC vectorizes table initialization inside `c_crc32`,
while the data-dependent update remains scalar.

### Measuring instruction selection

For a [paired measurement](../../perf/bench/kernels/cloud-selection.tsv)
use the kernel harness with optimized code in **both** slots. Take the
six `opt_*.s` files for distance, masks, scan, crc32, crc_table and
crc_update from `545c052b5`, change their symbol prefixes to `plain_`
throughout and substitute them for the corresponding `plain_*.s` files
in the [link command](../../perf/bench/kernels/run.sh) at `ae6155631`.
The `no-opt` and `no-opt reuse` slots now measure the earlier optimized
code. The harness verifies the answers before each run.

These are median ns per call on one EPYC core, pooling four runs of
three rotations each. Each distance or scan method has 60 samples
and each CRC method has 84. C uses the corresponding general table
routine for the prepared measurements.

| Operation | Before | After | C |
|---|---:|---:|---:|
| Distance, 64 × 0 | 86.1 | 91.5 | 51.7 |
| Distance, 64 × 64 | 295.8 | 302.4 | 274.1 |
| Distance, 64 × 512 | 1793.5 | 1794.2 | 1762.6 |
| Prepared scan, 64 × 512 | 1749.1 | 1756.7 | 1727.5 |
| CRC32, build table and process 64 bytes | 1712.4 | 1327.3 | 1520.0 |
| CRC32, reuse table for 64 bytes | 145.3 | 126.7 | 122.9 |
| CRC32, reuse table for 65,536 bytes | 167915.9 | 148875.9 | 148822.3 |

CRC32 saves 22% on the 64-byte call including setup and 11% on the
long update alone. This comparison is with scalar table code. System
zlib took 16,102 ns for 65,536 bytes. The Levenshtein interquartile
ranges overlap, with higher setup and short-distance medians. There
is no clear speedup there. The prepared scan spends most of its time
on a chain of operations depending on the previous iteration. The [recurrence experiment](#shortening-the-levenshtein-recurrence)
measures that chain separately from table setup.

**Replay cost.** At `5e118d493`, the release checker took 92,558
evaluator steps on `levenshtein_masks_placed` and 125,395 on
`levenshtein_scan_placed`. The corresponding `_placed_spec` counts
were 92,821 and 125,610. These are all within 0.05% of the fused
guard measurements above. To force fresh checks with library caching
enabled, the timing probes passed the literal plans through an extra
zero-argument function returning the original plans. Its cost is
included. These counts exclude search, lowering and the rest of the
certificate.

**Checking the shared selector on SHA-256.** If a left constant
already occupies the destination register, commuting the sum to use
an immediate can introduce a copy. This happens in `sha256_compress`
when adding 32 to an offset. `5e118d493` keeps the register ADD in
that case. It produces the same Levenshtein and CRC32 benchmark
executable as `ae6155631`, byte for byte.

With Callgrind unavailable, a local check single-stepped one compression
on the benchmark's 64-byte message and initialized 328-byte context.
Counting instruction addresses from `sha256_compress_program` through
the end of the export gave 49,785 at `545c052b5`, 50,377 with the
extra copies and 49,465 after the fix. These figures use the same
counter for all three versions. The Callgrind snapshot is unchanged.

### Shortening the Levenshtein recurrence

Each byte needs the previous byte's `pos` and `neg`. The
[direct loop](../../examples/owned-native/levenshtein.hthr) computes a
horizontal mask, shifts it and sets its low bit. The
[optimized loop](../../lib/native/bytes_level/bytes_level_polarity.hthr)
computes the complement, `keep`. The shift supplies the required low zero for free.
This also lets the complement of `xv` run in parallel with the addition.
[`scan_step`](../../examples/owned-native/levenshtein_proof.hthr) proves
the same two outputs for every input state and table.

Two [standard word rules](../../lib/native/function_ir/function_ir_rules.hthr)
then fire in both `scan` and `distance`. Write `overlap = eq & pos`,
`sum = overlap + pos` and `delta = sum XOR pos`.

* `xor_or_mask` lets `keep` consume `sum` directly. In
  `delta | (eq | pos)`, every bit the XOR could change is already set
  by the other operand. The XOR still runs for the second output.
* `masked_add_carries` replaces `(pos & (delta | eq)) << 1` with
  `delta XOR overlap`. XORing a sum with both addends recovers the
  incoming carry at each bit, already in the right position.

The longest arithmetic and logical path from `pos` back to `pos`
drops from 12 operations to 8 after the mask change and 7 after word rewriting.
The final path is AND, LEA (addition), OR, AND, SHL, AND, OR. This
counts dependencies, excluding moves and loads. Actual latency
depends on the processor. The in-range loop actually grows from 30 instructions to 31.
The certified scan grows from 251 to 274 bytes and saves two more
registers outside the loop. GCC 14.2 keeps the XOR on the path to
`keep` and both shifts in `c_scan_keep`. Giving GCC both rewrites
explicitly in `c_scan_carry` closes the gap on long texts.

[Measurements](../../perf/bench/kernels/cloud-recurrence.tsv) are median
ns per prepared scan on one AMD EPYC 9V74 core. At `796481a0a` we made
the first change by hand. “Source” includes the change of polarity
and regrouping the ORs. Each single-rule column
starts from that same source.

| Pattern × text | Old | Source | Bypass only | Carries only | Heather (both) | C keep | C carry |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8 × 8 | 23.6 | 19.4 | 18.6 | 17.8 | 17.7 | 17.0 | 14.9 |
| 16 × 32 | 103.9 | 78.2 | 69.1 | 73.3 | 66.0 | 70.8 | 61.6 |
| 64 × 64 | 209.0 | 148.5 | 134.1 | 142.6 | 126.3 | 143.8 | 125.7 |
| 64 × 512 | 1709.5 | 1198.9 | 1079.7 | 1148.7 | 1008.4 | 1147.5 | 1004.3 |

At 64 × 512, Heather takes 41% less time. The rules save 16% relative
to the changed source, or 27% of the total time saved. The middle 50%
of samples spans 995–1030 ns for Heather and 991–1029 ns for C carry.
With a fresh table each call, Heather goes from 1796.9 to 1092.7 ns,
against 1064.8 ns for C carry. Setup still matters on short inputs.
At 64 × 0 Heather goes from 86.5 to 89.1 ns, against 48.6 ns for C carry.

**Reproduction.** Run `scripts/bench-native --kernels` for current code
and disassembly. To isolate the changes, use the Levenshtein cases of
the driver at `796481a0a`. Use optimized code from `a90efc6fe` for both
`no-opt` slots, labeled `old`. Replace `H rebuild` with three scans
compiled by that earlier optimizer against the new source. Use the
source unchanged, substitute `sum` for `delta` in `keep` only, or
substitute `delta.bxor(overlap)` for `mh`'s right hand side only.
Give each a unique symbol and the same prepared mask table. Raise
`max_methods` to at least nine. Pool three full runs of this binary
pinned to CPU 2, giving 81 samples per scan and 54 per distance.
The new optimizer produces identical scan assembly to writing both
substitutions by hand with the old optimizer.

**Replay cost.** Using the [same timing probe](#measuring-instruction-selection)
on the new source with the earlier plan and the two-rule plan, the
release checker at `796481a0a` took 128,705 and 181,133 evaluator steps
for `levenshtein_scan_placed` respectively (+41%). The corresponding
`_placed_spec` counts were 128,918 and 181,346. This measures checking
the plan, excluding optimizer search, lowering and assembly.

#### Recovering the fast loop automatically

At `7a72bc80c`, `scan` once again uses the direct equations. The
[standard word pass](optimizer-design.md#choosing-a-mask-or-its-complement)
recovers the complemented mask. The two rules still fire independently.
The source proof of `scan_step` reduces to `refl`. In the first automatic
schedule the code recovered the positive mask immediately after the
shift. Delaying that complement until after the OR producing the new
`pos` restored the previous register allocation and instruction order.

To compare with the hand-written source at `99931fe3b`, run
`scripts/bench-native --kernels` at both revisions. Compare
`opt_scan.s` and `opt_distance.s` after removing comment lines.
Both comparisons give identical assembly, including the certified 274
and 564 bytes respectively. The stack budget comments change because
the original equations need fewer temporary ids. In the current report
`no-opt` uses the direct equations. The independent distance comparison
also includes earlier optimizer changes to table setup.

**Cost of checking the optimization.** A [shared proof](owned-native-cli.md)
checks the proposed merged input separately at the executable and
specification schemas. The kernel then checks the word patches and
the remaining plan once. Totals below count evaluator steps for the
placement and replay theorems, including both input checks and their
composition. They exclude search, lowering and assembly.

| Source and certificate | Scan | Distance |
|---|---:|---:|
| Hand-written complement, separate proofs | 363,183 | 710,233 |
| Direct equations, separate proofs | 545,161 | 892,207 |
| Direct equations, shared proof | 369,805 | 706,771 |

Sharing saves 32% of those steps for the scan and 21% for distance.
Relative to hand-written polarity the scan costs 1.8% more and
distance costs 0.5% less. The generated scan certificate grew from
224,889 to 237,857 bytes with the extra input literal.

At `ccc378a14`, [matching across independent instructions](optimizer-design.md#matching-across-independent-instructions)
preserved the generated assembly of both routines. For the same direct
equations, the shared proofs took 378,319 steps for scan and 715,515
for distance, increases of 2.3% and 1.2% over the adjacent matcher.
These counts measure placement and replay. They exclude the search
for an optimization plan. Trying an exact prefix first saved 557 scan
steps but repeated comparisons on interleaved inputs, so the matcher
uses a single selection walk.

To repeat the count, check all three certificates under the same
release checker. For the hand-written version use the example at
`99931fe3b`. For separate proofs on the direct version, disable the
short-routine sharing decision in `stage_input` by replacing
`large || input.body.propose(patches).changed` with `large` when
generating the certificates. Keep the word pass enabled. For each
variant force fresh checking by replacing the literal `True` in the
certificate's `_merge` definition with `401.same(401)` using a distinct
numeral for each file. Use `heather check --timings` and sum `eval_steps`
of item rows for `_placed`, `_placed_spec`, `_input_eq_*`, `_replay_*`,
`_place_one_*`, `_place_all_*` and their specification counterparts.
The counts include the small identity test.

#### Multiple windows and register pressure

At `d6965135c`, the [two native examples](../../examples/owned-native/word_scheduling.hthr)
exercise the [standard scheduler](optimizer-design.md#multiple-windows-in-a-leaf).
`step_twice` repeats the Myers update with the same equality mask. Both
`xor_or_mask` and `masked_add_carries` fire twice in a single replay
proof. Its certified body is 123 bytes, compared with 129 bytes with
`--no-optimize`.

`pressure_mask` keeps four values across a mask computation. At
`c9fcf4218` the independent sum followed the mask. The plan chose
`Saving(3)`, saving R12, R13 and R14 in a 24-byte frame. At `2481ca1e7`
the sum runs first, freeing R8 for the complement of `y`. The body
fits in caller-saved registers. Removing three saves, three restores
and two stack adjustments cuts the certified body from 111 to 73 bytes.
The outer C wrapper stays the same.

To reproduce the comparison, use the same example source at both
revisions and inspect the certified region of each object.

```sh
target/release/heather native owned examples/owned-native/word_scheduling.hthr pressure_mask --asm /tmp/pressure.s
cc -c /tmp/pressure.s -o /tmp/pressure.o
objdump -M intel -d /tmp/pressure.o
```

The original `scan` and `distance` still produce identical assembly
apart from comments. Rechecking the same certificates with the same
release checker and the counting procedure above gave the following
placement and replay totals.

| Matcher | Scan | Distance |
|---|---:|---:|
| One window per leaf (`6ed6f3c86`) | 378,319 | 715,515 |
| Multiple windows and scheduling (`2481ca1e7`) | 364,501 | 702,153 |

#### Where to optimize after the recurrence

At `43cb8dc78` the main gap on short independent pairs was mask
construction. The following exploratory measurements use the kernels
driver on an EPYC 9V74, pinned to CPU 2, with 128 pairs per size, three
rotations per run and medians pooled over three runs (ns per call).
Each method was checked against the one-row oracle. The assembly
variants were local experiments outside the certificate.

| Pattern × text | Heather | Reassembled control | Fixed | Indexed | Inline | C carry |
|---|---:|---:|---:|---:|---:|---:|
| 0 × 0 | 33.3 | 31.7 | 32.2 | 32.3 | 29.0 | 22.9 |
| 64 × 0 | 95.6 | 95.3 | 82.1 | 65.3 | 64.0 | 56.2 |
| 8 × 8 | 60.5 | 60.1 | 58.7 | 55.0 | 53.3 | 49.0 |
| 16 × 32 | 125.9 | 128.4 | 119.8 | 117.4 | 109.6 | 103.5 |
| 64 × 64 | 238.4 | 242.3 | 226.9 | 207.4 | 204.4 | 199.8 |
| 64 × 512 | 1195.6 | 1209.6 | 1204.1 | 1218.1 | 1226.3 | 1194.3 |

The control reassembled the disassembly of `opt_distance`. Fixed
removed the two table guards and their miss paths under the benchmark's
256-entry assumption. Indexed also used base-plus-index byte loads in
both loops and `or [base + index*8], bit` in the builder. Inline also
put the fill and mask construction in the caller. A second series
without inlining measured 239.4, 224.2 and 210.3 ns for Heather,
Fixed and Indexed at 64 × 64, against 205.4 ns for C carry.
The indexed change alone, keeping the checks, took 240.6 ns.
Small differences on long texts varied between runs.

1. Version loops under an explicit length test, retaining the generic
   path. Later, prove the length at entry and transfer it to callees.
2. Select indexed updates after proving that the same slot is read and
   written, with no intervening effect. Measure in combination with the
   guard change and alone.
3. Investigate preserving registers across calls, selective inlining
   and tail calls. The caller spends 22 stack accesses around two calls.
4. Separately measure empty-input returns, common prefix and suffix
   trimming, prepared patterns and thresholded distance on realistic
   distributions. For throughput, try independent comparisons in SIMD lanes.

A temporary Heather experiment also distributed the shift over the AND
in `keep`. With `x = eq | neg`, `moved = (sum | eq | pos) << 1` and
`gate = (~neg) << 1`, the new positive mask was
`(delta ^ overlap) | (moved & (gate & ~x))` and the negative mask was
`x ^ (moved & (gate & x))`. The longest logical path fell from seven
operations to six at the cost of more instructions. On prepared 64 × 512
scans the pooled medians were 1201 ns originally and 1245 ns factored.
There was no consistent win, so keep the current recurrence.

#### Checked loop versioning and indexed OR

The first two changes above now run in the shared Heather optimizer and
lowering. Neither requires a change to the Levenshtein implementation.

* [Versioning](../../lib/native/bytes_level/bytes_level_version.hthr)
  splits a small byte-indexed update loop at routine entry. The proof
  checks that two scratch ids are dead and starts both arms with the
  same body. Replay learns that the table length equals 256 in the
  true arm. The loop must preserve that fact before replay can remove
  the per-byte guard. Other lengths keep the checked loop. The cost
  policy leaves the larger read-only scan alone.
* [Indexed OR](../../lib/native/bytes_level/bytes_level_update.hthr)
  recognizes a 64-bit load, OR and store at the start of a short leaf.
  The planner checks that all seven intermediate values die there.
  The lowering checks the eight instructions, both address calculations
  and the available registers. Its proof uses the original read and write
  permissions at the same address. No general alias analysis is needed.
  Both builder arms use the instruction. The scan is unchanged.

At `fbb3ec6fb` the 256-entry builder ran this loop. The length test
and fallback are outside it.

```asm
loop:
    cmp   r9, rcx
    jae   done
    lea   r10, [rdx+r9]
    movzx r10, byte ptr [r10]
    mov   r11d, 1
    or    qword ptr [rdi+r10*8], r8
    shl   r8, 1
    add   r9, 1
    mov   esi, 256
    jmp   loop
```

Each indexed OR replaces 20 bytes with four. The certified body of
`distance` grew from 564 to 641 bytes with versioning and fell to 609
with both changes. The next section covers deleting
the unused `r11d` definition and preserving the known length in `rsi`
across the back edge. The [indexed byte load](#indexed-byte-loads) below absorbs the LEA.

The table reports median ns per **fresh distance**, including fill,
mask construction and scan. The 64 × 0 row isolates setup and call
overhead. Each variant used the same inputs and passed the row oracle.

| Pattern × text | Before | Version only | Indexed OR only | Both | C carry |
|---|---:|---:|---:|---:|---:|
| 0 × 0 | 33.0 | 33.3 | 33.0 | 32.1 | 25.3 |
| 64 × 0 | 96.5 | 87.5 | 87.8 | 75.5 | 60.0 |
| 8 × 8 | 62.7 | 60.3 | 59.2 | 60.4 | 50.7 |
| 16 × 32 | 122.1 | 119.3 | 113.7 | 113.3 | 104.6 |
| 64 × 64 | 229.9 | 225.7 | 221.3 | 216.0 | 203.8 |
| 64 × 512 | 1193.9 | 1175.3 | 1192.9 | 1167.5 | 1153.6 |

Together these cut 64 × 0 time by 21.7% and 64 × 64 by 6.0%.
The short pattern cases vary across runs. For long texts the unchanged
scan dominates, so take small differences there as noise.

To repeat the comparison, use `opt_distance` at `43cb8dc78`, at
`0effae90b`, and at `fbb3ec6fb` with indexed OR enabled. For the indexed-only variant
make `Routine::byte_version` return `None` and regenerate the certificate.
Give the four functions distinct symbols and time them alongside the
C carry variant in the [kernels driver](../../perf/bench/kernels/bench.c).
Use the sizes above, 128 pairs and three rotations per run. These are
pooled medians from five runs pinned to CPU 2 on the EPYC 9V74, giving
75 samples per method and size. The C code used `cc -O3 -mpopcnt`.

**Checking cost.** With versioning, the two schemas initially checked
the builder independently. The same placement and replay count as above
rose from 702,153 steps before versioning to 935,221. Sharing the
builder proof through `stage_input` brought it to 785,086 (16.1% fewer
than separate checks, 11.8% above the earlier baseline). The two input
checks cost 59,852 and 60,113 steps and the shared replay cost 143,749.
The distance certificate grew from 500,719 to 506,444 bytes with
sharing. The generated program bytes stayed identical. To compare the
last two counts, use the procedure above with and without the
`version_input` probe in `stage_input`.

#### Eliminating the two constant moves

The fast loop above originally reloaded two literals every iteration.
They came from different decisions in the shared optimizer.

* At `a345dcf3a`, the [register planner](../../lib/native/bytes_level/bytes_level_plan.hthr)
  uses the reads after the definition on this path. The fallback still
  branches on the comparison, so the shared live set keeps its id.
  In the fast arm no one reads the proven bit. A folded file fact
  suffices and `mov r11d, 1` disappears. Values that escape the arm
  or have a later register use still need a register.
* At `bd61574f2`, [search](../../lib/native/bytes_level/bytes_level_search.hthr)
  keeps an otherwise foldable word copy when its output feeds the
  source parameter's slot on a back edge. Replay must still accept
  the source as live. The copy from the table length to the next
  length then coalesces in RSI. Folding that copy had forced
  `mov esi, 256` on every iteration. The comparison at entry and
  the proof of the length inside the loop are unchanged.

The fast loop now executes eight instructions per pattern byte, down
from ten. Its back edge spans 26 bytes, down from 38. Each change saved
six bytes in both `masks` (129 → 123 → 117) and `distance` (609 → 603 →
597). Neither change touched the fallback instructions. Rechecking
both distance certificates with the same release checker gave 785,086
placement and replay steps before and 779,822 after. This count excludes
search and register planning.

```asm
loop:
    cmp   r9, rcx
    jae   done
    lea   r10, [rdx+r9]
    movzx r10, byte ptr [r10]
    or    qword ptr [rdi+r10*8], r8
    shl   r8, 1
    add   r9, 1
    jmp   loop
```

The isolated 64-byte builder took less time in each of five runs.
The first change alone gave the lowest pooled builder median. Whole
distance measurements were sensitive to layout. At 64 × 64 the ordinary
build took 218.3 ns before and 218.5 ns after. Aligning the function
entries to 64 bytes gave 214.7 and 212.5 ns. The instruction savings
are reproducible. The whole-call difference is inconclusive.

| Median ns per call, aligned entries | Before | Dead literal folded | Both | C |
|---|---:|---:|---:|---:|
| Builder only, 64 bytes | 46.8 | 42.3 | 44.0 | 42.4 |
| Fresh distance, 64 × 0 | 74.4 | 77.9 | 71.5 | 56.0 |
| Fresh distance, 64 × 64 | 214.7 | 217.9 | 212.5 | 193.0 |

Use the same driver and CPU as above with four methods (`c2b048cd0`,
`a345dcf3a`, `bd61574f2`, and C). Compare `distance` against C carry
and the row oracle. For the builder alone, check each of 128 patterns
against a fresh 256-word reference, then time only the OR updates on
one warm table without clearing it between calls. Give each method
each timing slot three times per run, yielding 60 samples after pooling
five runs. Align only the public symbol at the start of each Heather
assembly file for the aligned series.

#### Indexed byte loads

At `8dfee2823` the [register planner](../../lib/native/bytes_level/bytes_level_plan.hthr)
folds a single-use byte address into the following load. In the fast
builder loop the two instructions above become one five-byte instruction.

```asm
    movzx r10, byte ptr [rdx+r9]    # 4e 0f b6 14 0a
```

That leaves seven instructions over 23 bytes from the comparison
through the back edge. Both arms of the builder and the scan each
save three bytes. In particular, the three static sites in `distance`
save one instruction per pattern byte and one per text byte. The
same selection works on CRC32 input bytes. At `f2d5cc5a1`, the planner
that can spill to the stack also tries the pair. That removes the
last separate byte address in `row_distance` and takes the numeral
lexer from two to five indexed loads.

| Certified bytes, excluding the System V shim | `0882731cd` | Indexed MOVZX |
|---|---:|---:|
| `masks` | 117 | 111 |
| `scan` | 274 | 271 |
| `distance` | 597 | 588 |
| `row_distance` | 737 | 731 |
| `crc_update` | 82 | 79 |
| `lex_numeral` | 1805 | 1789 |
| `lex_slot` | 219 | 216 |

Fresh checks of the two `distance` certificates both took 779,822
placement and replay steps using the [same counting method](#recovering-the-fast-loop-automatically)
with distinct numerals 819 and 820. This measures the unchanged
optimizer replay. Register planning and machine-code checking are
outside that count.

The timing comparison uses the driver above with three methods
(previous Heather, indexed Heather, C carry), 128 inputs and CPU 2
on the EPYC 9V74. Check distances and prepared scans against the row
oracle and each builder against a fresh reference table. Time the
builder alone with the warm table as above.

To account for code layout, place the two Heather entries for each
function at the same offset modulo 64. Change only the first
`.p2align 4` in each file to `.p2align 6` followed by 0, 16, 32 or 48
bytes of padding before the public label. Cycle through the four
layouts five times with three timing rotations per run. This gives
45 samples per method per layout and 180 per pooled median.

| Median ns per call, pooled | Before | Indexed MOVZX | C |
|---|---:|---:|---:|
| Builder only, 64 bytes | 42.8 | 37.6 | 40.2 |
| Fresh distance, 64 × 0 | 71.3 | 67.6 | 55.4 |
| Fresh distance, 64 × 64 | 220.4 | 215.3 | 202.5 |
| Fresh distance, 64 × 512 | 1231.1 | 1211.2 | 1233.1 |
| Prepared scan, 64 × 64 | 148.0 | 145.5 | 144.2 |
| Prepared scan, 64 × 512 | 1170.5 | 1189.3 | 1163.6 |

The isolated builder took 12% less time pooled. It improved by
12.5–15.1% at offsets 0, 16 and 32, then regressed by 2.1% at 48.
Fresh 64 × 64 distance ranged from 1.2% slower to 3.6% faster.
The long prepared scan slowed down at three of four offsets. The
smaller code and fewer instructions hold across layouts. A general
speedup for scanning or whole calls remains unproven.

For CRC32, compare the two `crc_update` loops with `c_crc_update`
using the same four layouts and rotations. Prepare the tables outside
the timings and check every result against the bitwise reference.
The indexed version removed one instruction per byte. The pooled
timings were close, with the largest difference at 4096 bytes switching
direction across layouts. The separate LEA for the 32-bit table read
remains in both versions.

| Prepared CRC32, median ns per call | Before | Indexed MOVZX | C |
|---|---:|---:|---:|
| 64 bytes | 141.7 | 141.4 | 136.3 |
| 1024 bytes | 2509.5 | 2527.3 | 2506.3 |
| 4096 bytes | 9944.7 | 10067.3 | 10123.5 |
| 65536 bytes | 162539.8 | 162621.3 | 163059.2 |

#### Loop rotation

At `67ae005ae` [loop rotation](optimizer-design.md#loop-rotation)
moves the unconditional jump out of the steady state. This is the
fast loop of `masks` in the certified object, with labels substituted
for addresses.

```asm
    jmp   test
work:
    movzx r10, byte ptr [rdx+r9]
    or    qword ptr [rdi+r10*8], r8
    shl   r8, 1
    add   r9, 1
test:
    cmp   r9, rcx
    jb    work
```

The first jump skips the work when the pattern is empty. From `work`
through `jb` the loop is six instructions over 21 bytes, down from
seven over 23. The fallback arm, the prepared scan, all three sites
inside `distance`, the row initializer and the CRC32 update also rotate.
The total code sizes in the indexed MOVZX column above stay the same.
One short jump moved. The scan still has its per-byte table check.

Compare `3ad6ca50a` and `67ae005ae` using the same C references,
input checks, warm builder, CPU and four matched offsets as above.
Two series of five runs per layout give 90 samples per method per
layout, 360 per pooled median. Compiler checks ran on other cores.
Compare within this table, since machine load varies between runs.

| Median ns per call, pooled | Before | Rotated | C |
|---|---:|---:|---:|
| Builder only, 64 bytes | 44.7 | 43.9 | 45.0 |
| Fresh distance, 0 × 0 | 46.8 | 47.2 | 35.6 |
| Fresh distance, 64 × 0 | 91.4 | 85.2 | 75.1 |
| Fresh distance, 64 × 64 | 248.8 | 240.8 | 218.8 |
| Fresh distance, 64 × 512 | 1305.0 | 1286.4 | 1210.4 |
| Prepared scan, 64 × 64 | 158.8 | 156.8 | 151.8 |
| Prepared scan, 64 × 512 | 1183.7 | 1188.6 | 1171.7 |
| Prepared CRC32, 0 bytes | 5.6 | 6.0 | 4.1 |
| Prepared CRC32, 64 bytes | 145.8 | 145.2 | 141.5 |
| Prepared CRC32, 4096 bytes | 9727.0 | 9736.4 | 9621.3 |

Fresh 64 × 64 distance took 3.2% less time pooled. At offset 16 it
took 9.9% less and at the other three offsets only 0.1–0.3% less.
The isolated builder improved 1.4–3.4% at offsets 0, 16 and 32 but
regressed 16.5% at 48. The long scan and CRC32 were essentially flat.
The reduced branch count is reliable. Its timing benefit depends on
layout, and an empty loop pays for the new entry jump.

Fresh checks of the `distance` optimizer proofs still took 779,822
placement and replay steps on both sides, using the
[same counting method](#recovering-the-fast-loop-automatically)
with 820 and 821. The rotated loops certify in one piece each.
The generated `distance` certificate fell from 507,026 to 250,700
bytes with the same symbol, `opt_distance`. The step count excludes
these machine-code proofs.

## What the table says

**SHA-256 compression, ns per block**, the minimum of the samples, at
opt-level 3 (the release profile) and opt-level 0 (the dev profile), four
implementations:

| row | what it is |
|---|---|
| linked | `heather_linked::sha256::block::compress_spans`: one call into compiled Heather (`Sha256::compress`) |
| mirror | `benches/native/mirror.rs`: the Heather source in Rust, function for function |
| textbook | `benches/native/textbook.rs`: everything in locals, as a textbook writes it |
| sha2 | the `sha2` crate's `compress256`, with the backend it chose (the CPU's SHA extensions where present, else its scalar code) |

The linked row is the same assembly in both columns; it is there in the
opt-level 0 column so a reader sees that, and because the Rust around the
call differs.

**SHA-256 stream, MB/s**: one MiB and 37 bytes hashed whole (the padding
takes a second block), the same four. The linked row is
`heather_linked::sha256::stream::digest`, every byte of the work compiled
Heather.

**Linked compression, counted**: instructions executed inside
`sha256_compress` per block, exactly (callgrind over 200 blocks,
`--toggle-collect=sha256_compress`), and calls per block. **This is the
optimizer's counter**: exact, repeatable, the same on every x86-64 machine,
so a pass that lands moves it and says by how much. The breakdown joins
callgrind's per-instruction counts with `objdump -d -M intel` of the same
binary and sorts each instruction into a kind (`frame loads/stores` is a
`mov` through `[rsp…]`: registers saved round a call, mostly; `byte
loads/stores` is the span traffic; `call/ret/frame` includes the stack
pointer's adjustment). The kinds are in `callgrind.rs`. Without valgrind
the section says "not measured" and nothing fails.

**compile-x86, seconds**: wall time of `heather compile-x86` for each
SHA-256 row of `crates/linked/generated/EXPORTS.tsv`, as `scripts/linked`
runs it (release binary, generator, certificate checked). *Cold* is against
an empty native-image store of the row's own, so it includes elaborating
and imaging every module the row imports; *warm* is the same compile again
over that store, which is generation and the certificate check. Rows run
one at a time. These are wall-clock times of a multi-threaded process and
are the noisiest numbers here.

**Scanner over `lib/**/*.hthr`**: MB/s of the linked scanner
(`heather_linked::scanner::Scanner`, every token) and of the Rust lexer
(`heather_syntax::lexer::lex_rust`), release; and instructions per byte of
each, counted as callgrind's total for cutting the corpus minus its total
for only reading it.

## Complete lexer and prefix reads

Run `scripts/bench-native --lexer` on x86-64 Linux. This measures complete
token construction with the [linked readers](../../crates/linked/benches/native/lexer.rs)
and Rust in the same release binary. The existing scanner row measures
cuts alone on the linked side. No scanner is installed globally.

- Walk `lib/**/*.hthr` once in sorted order. Before timing, compare token
  kinds including values, spans and EOF, or the first error span and text.
  Count sources that needed Rust fallback. Repeat the comparison with
  `lex_while` keeping eight tokens, which exposes the stopping position as EOF.
- Alternate which reader runs first over ten paired rounds. Each full
  sample visits the corpus once. Each prefix sample averages 32 passes.
  Both include dropping the resulting vectors. `--quick` uses two rounds
  of one pass each for a smoke check.
- The untimed comparison counts linked reader scratch slices. Numerals
  receive the full eight-word local buffer or a larger heap buffer.
  Quoted literals use a word per interior byte. The cumulative and largest
  byte counts exclude token storage and allocator overhead.
- With Valgrind, subtract a read-only pass from each full Callgrind
  instruction total and divide by corpus bytes or returned tokens including
  EOF. The paired profiles remain in `target/bench-native/callgrind.lexer-*.0.out`.
  Use `--no-count` to skip profiling. Prefix reads report time per corpus
  pass because they leave most source bytes untouched.

See the [recorded comparison](../../perf/bench/lexer.md) for the default
decision and the measured cost of stepping the automaton.

## Data structures

`benches/native/data_structures.rs`: algorithms and data structures written
as `owned fn`s, linked (`crates/linked/generated/OWNED.tsv`), and run
against Rust baselines over workloads chosen to pull them apart. Each
**structure** has workloads and implementations; a **workload** is a
starting buffer of words and a stream of operation words, an
**implementation** a `fn(&mut [u64], &[u64]) -> u64` that runs the stream
over the buffer and answers a checksum. Before anything is timed or counted
every implementation is held to the structure's first one on every
workload: the same checksum and, for the same algorithm, the same buffer
afterwards.

| structure | workloads (each at n = 256 and 4096) | implementations |
|---|---|---|
| `uf`: union-find, path halving, smaller root under larger (`uf_find`, `uf_union` of `lib/_tests/lang/ownership/owned_union_find_tests.hthr`) | `chain`: n−1 unions building the path 0 → … → n−1, then a find of every element from the deepest (path compression's worst case); `balanced`: blocks merged pairwise (a tree of depth log n), then every element found in a shuffled order; `mixed`: 4n random unions and finds, even odds | `rust`: the same algorithm in Rust (the reference); `linked` |
| `sort`: u64 in place (n = 256 and 4096) | `random`, `sorted`, `reversed`, `duplicates` (eight values) | `rust`: insertion sort, the source's algorithm (the reference); `std`: `slice::sort_unstable`. `sort_u64` (examples/owned-native/nested.hthr) is not linked yet: `issues/owned-sort-u64-linking-cost.md` |

A case is `ds/<structure>/<workload>/<n>/<implementation>`. Per case the
table shows, per operation (per element for sorting):

- **ns O3 / ns O0**: the minimum time of a run, the buffer's reset from the
  workload's start included (it is in every implementation's time alike),
  at the release profile and at `bench-o0`. The linked row's code is the
  same assembly in both; only its Rust glue changes.
- **instr**: callgrind's count of one run inside `ds_measured` (the reset,
  the stream's decoding and the calls included): comparable across rows,
  release build.
- **kernel** (linked rows): the count inside the linked symbols alone
  (`--toggle-collect` on each): compiled Heather only, exact, independent
  of the machine and of rustc. **This is the data structures' optimizer
  counter**, as the compression's instructions per block is SHA-256's.
- **× time, × instr**: the row against the structure's reference at
  opt-level 3: the gap an optimizer round is closing.

`--ds <filter>` takes the cases whose id contains the filter (`uf/`,
`uf/chain`, `/4096/`), skipping SHA-256, the scanner and the compiles: the
inner loop of a round on one structure is
`scripts/bench-native --ds uf/ --quick --no-count` for times in seconds, or
without `--quick` for the counters.

### Adding a structure

The workloads are written so the next verified structure (a sparse set, a
SWAR hash table, an Eytzinger search) plugs in without touching the report:

1. Link its `owned fn`s: one line each in `crates/linked/generated/OWNED.tsv`,
   then `scripts/linked` (`crates/linked/CLAUDE.md`). The wrapper in
   `generated/owned.rs` is safe where the module proves
   `<function>_pres_total`.
2. In `data_structures.rs`, write the workload generator (a buffer and an
   operation stream, say triples `[tag, a, b]` as union-find's) and two
   runners over it, the linked one calling `owned::<function>` and the Rust
   baseline doing the same work idiomatically, both `fn(&mut [u64], &[u64])
   -> u64` folding answers with `mix`.
3. Add the entry to `structures()`:

   ```rust
   Structure {
       key: "sparse", title: "Sparse set (insert, remove, contains)", unit: "op",
       workloads: sparse_workloads,
       impls: &[
           Impl { name: "rust", what: "Rust, the same layout", run: sparse_rust, symbols: &[] },
           Impl { name: "linked", what: "linked: ss_insert, ss_remove, ss_contains", run: sparse_linked,
                  symbols: &["ss_insert", "ss_remove", "ss_contains"] },
       ],
       same_buffer: true,
   },
   ```

   `same_buffer: false` where the baseline is a different algorithm (only
   the answers are compared then). Name the linked row `linked` (what
   `--check` holds to its time) and list in `symbols` every exported symbol
   it calls; they must not call one another (a callgrind toggle is a flip).
4. `scripts/bench-native --ds sparse/ --save` records its rows into the
   snapshot, keeping the others.

## The mirror, and why it is written that way

The question the table answers first is *code gap or compiler gap*: how
much of the distance to the textbook is the shape of our source (a context
of big-endian bytes in memory, every word read a byte at a time under a
length test, the working variables moved through memory every round, the
round constant found by halving), and how much is what our compiler does
with that shape. The mirror is that shape in Rust, so LLVM's opt-level 3
over it is a bound on what a good compiler gets from our source, and
opt-level 0 over it is roughly what a compiler gets with no optimization.

So the mirror follows the Heather source exactly: one Rust function per
`runtime fn`, the span words of `stored_words.hthr` as functions, a
`decreases` function that calls itself last as a loop (our compiler makes
it one too). Before anything is timed, `check` in `main.rs` holds the
mirror to the linked code **byte for byte**: the whole context after
`init`, after each `update` of a message cut in parts, after `finish`, and
after `compress`; and every implementation to the `sha2` crate's digest.
When the Heather source changes, the check fails until the mirror follows
it, which is what keeps the mirror's numbers about our source.

Two differences remain and are deliberate: Rust indexes a slice with its
own bounds check after the source's length test (LLVM removes some), and the
mirror's span accessors are free functions that LLVM inlines at opt-level
3. Reading the two columns together says how much inlining is worth.

## The snapshot

`crates/linked/benches/baseline.tsv`, recorded on the cloud box (the
reference environment, `docs/infrastructure/cloud-benchmarks.md` §1). `env` rows name the
cpu, rustc, commit, date and the `sha2` backend; `measure` rows are
`key value unit`, the key saying the profile and case
(`time/release/sha256/block/linked`), the count
(`count/sha256/block/instructions`) or the compile
(`compile/sha256_compress/cold`), and for the data structures
`time/<profile>/ds/…`, `count/ds/…` and `count/ds/…/linked/kernel`. Only
minimums (and best MB/s) are recorded. A `--data-structures` or `--ds` run
with `--save` replaces only the measures it took, and is refused on
another cpu or rustc than the snapshot's (re-record the whole snapshot
then).

`--check`:

| what | fails when | why |
|---|---|---|
| the compression's count (`count/sha256/block/instructions`) | it rose at all | exact and deterministic over fixed input: a moved counter is a change in the emitted code, not noise |
| the scanner's count (`count/scanner/…/per-byte`) | it rose by more than 1% | exact too, but its input is `lib/`, which every library round edits; the mix of tokens drifts by fractions of a percent |
| a data structure's kernel count (`count/ds/…/linked/kernel`) | it rose at all | inside the compiled Heather alone over a fixed workload: exact, as the compression's is |
| a data structure's whole-run count (`count/ds/…/<implementation>`) | never; printed | it includes Rust (the glue, or the baseline), which moves with rustc |
| a linked time | ≥ 1.25× slower on the snapshot's cpu and rustc | the kernel suite's threshold and reasons (`docs/infrastructure/benchmarking.md`) |
| a reference time, a compile time | never; printed | the references are Rust's, not ours, and compile times are the noisy wall clock |

Any moved counter is printed, and a fall is a hint to re-record. A run on
another cpu or rustc compares only the counters and exits 3
(`shape-only`), as the kernel suite does.

**Re-record** (`--save`) when a change to the lowering, the emitter or a
linked module moves the counter, and say so in the commit with the old and
new instructions per block; when the machine or toolchain changes; or when
the mirror changes because the source did. A pass that lands names its
counter's move in its PR: that is how the optimizer's progress is read.
