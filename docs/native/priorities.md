# Native compiler priorities

> **History.** These were the priorities for the compiler before the K1 cutover. The current order of
> work is in [The native compiler](compiler-design.md#16-order-of-work).

**16 December 2026** · [Architecture](architecture.md) · [Research map](../research-tree-map.md)

**Goal** — prove that a call to the public System V symbol returns the
Heather source result and performs only the permitted writes.
`EndToEnd` covers the middle of that proof, from the reflected program
to machine code. The two ends have different coverage.

**Linked coverage** · 100 programs expose 103 symbols. The kernel checks
**83/83** owned source proofs through the public adapter, with closed
preconditions on well-coded inputs. The other **20/20** public symbols
come from **17** runtime programs. A new owned function still needs its
own source proof. See the assembly header's `# source` and `# precondition`
lines and the [limits of the claim](owned-native-cli.md#agreement-with-the-heather-source).

## P0 · Four parallel tasks and their integration

**R** proves which source value and writes to expect. **S** identifies
what the caller observes. **T** connects the two. **B** shares the
backend across both front ends. **A** supplies its call frames.

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **R** · [Source reflection](../../issues/owned-fn-source-pin.md) | [CC](../../lib/native/solver/cc_native.hthr) and [CutSat](../../lib/native/solver/cutsat_native.hthr) regenerate all 110 routines without manual comparison ordering. The [generator](../../scripts/owned-pin/README.md) derives paired updates and short-circuit returns. | CutSat needs hints for two dependent loop branches and one large call proof. | Derive those branches and the call evidence from source types. |
| **S** · [System V](../../lib/native/bytes_level/bytes_level_sysv.hthr) | **103/103** labels certify. [Scratch arrays](../../lib/native/bytes_level/bytes_level_sysv_array_stack.hthr) combine with stack arguments, guards and hidden results. Borrowed record addresses can occupy the last result slot. | [8-byte](../../lib/std/arch/x86_64/x86_64_copy_word.hthr) and [16-byte](../../lib/native/bytes_level/bytes_level_copy_pair.hthr) copies handle overlap. A [two-instruction proof](../../lib/native/bytes_level/bytes_level_copy_run.hthr) derives the 16-byte transfer from a checked run. | Carry source readability through general lowering. Support other lengths. |
| **B** · [One backend](../../issues/bytes-level-translation.md) | **17/17** runtime programs, ELF workers and owned code use shared lowering. The [reference compiler](../../lib/native/function_ir/reference/README.md) is outside production imports. | [Comparison](../../scripts/bytes-level-compare) uses original source for three optimized programs the reference compiler refuses. | Measure throughput and refusals on the same workloads. Keep [execution checks](../../scripts/bytes-level-crosscheck) independent. |
| **A** · [Stack arguments](../../issues/bytes-level-parameter-abi-cap.md) | [Lowering](../../lib/native/bytes_level/bytes_level_incoming_entry.hthr) copies just the live words. Unguarded public calls use [checked frame sizes](../../lib/native/bytes_level/bytes_level_placed.hthr) including callees. | Words 7–262 share 256 slots with spills and saves. Guarded entries still use the conservative table. | Check smaller guarded bounds without changing when the program reports exhaustion. |
| **T** · [Source to public symbol](../../lib/lang/ownership/owned_pin_framed.hthr) | **83/83** owned exports prove the result and write-back. Each [client](../../lib/lang/ownership/owned_pin_client.hthr) checks both encoders and admission. | The [coverage test](../../crates/cli/tests/linked_exports.rs) checks argument order, one exact length bound per sequence and use of the result in each output. Each function needs a witness. | Generate coverage from signatures. Prove algorithm laws separately. |

### What those checks look like

- **R → T** · Use `generate pin_auto("histogram", histogram::program);` after
  `prove_spec_total`. For keys `[1, 0, 3, 1]` and counts `[u64::MAX, 4]`,
  the result is `[0, 6]`. Index 3 is skipped and the first counter wraps.
- **R** · [Record views](../../lib/_tests/lang/ownership/owned_pin_record_tests.hthr)
  can return `q`, a scalar and `p` from `(p, q, n)`. The generator uses
  the field order of each source record. Swapped fields, a changed scalar
  and a non-word field all fail distinct checks.
- **T** · A function that returns only `x` gives the same answer on
  `[x, y, z]` and `[x, z, z]`. A [separate argument proof](../../lib/_tests/lang/ownership/owned_pin_boundary_tests.hthr)
  detects the missing `y`. For a sequence `xs`, coverage requires
  `xs.len() < Nat::pow(2, 64)`. A premise of `False` or a bound on a
  different field cannot stand in for that check.
- **T** · [CutSat's constant row](../../lib/_tests/lang/ownership/owned_pin_cutsat_tests.hthr)
  says `1 ≤ 0` and has proof id 7. With zero rounds the entire buffer
  stays unchanged. With two rounds the answer is 1 and the buffer starts
  `[1, 1, 7]`. The kernel rejects a claim with the right answer but the
  old buffer. A [linked test](../../crates/linked/tests/cutsat.rs) checks
  all 13 words at the public symbol.
- **B** · A scanner certificate checks `scan_token` on a borrowed slice
  and `scan_begin`, `scan_step` and `scan_accept` on words. Each proof
  names the same byte array and its own label offset.
- **S** · `abi_triple_stats([10, 3, 25, 7, 15])` writes `(3, 25, 60)` at
  offsets 0, 8 and 16 and returns the destination address in RAX.
  The caller supplies a separate writable span of at least 24 bytes.
  The [entry](../../crates/linked/generated/abi_triple_stats.s) needs 16
  stack bytes for the wrapper and none for the body. The previous bound
  of 384 bytes included a 368-byte allowance for the body.
- **S → T** · [Two borrowed windows](../../examples/owned-native/borrowed.hthr)
  return nine words including two addresses, two lengths and a tag passed
  on the stack. The [CSV proof](../../examples/owned-native/kernels.hthr)
  requires `start ≤ n ≤ line.len() < 2⁶⁴` and checks the stopping index.
- **S → T** · [`get_both(p, n)`](../../lib/_tests/lang/ownership/owned_record_view_tests.hthr)
  returns `(n, n, &p)`. The source proof checks both fields, and the
  [entry proof](../../lib/_tests/native/bytes_level/bytes_level_sysv_view_tests.hthr)
  checks a single address at offset 16. Reading through it requires a live loan.
- **S** · [Copying 16 bytes](../../lib/_tests/std/arch/x86_64/x86_64_copy_pair_tests.hthr)
  from offset 0 to 9 overwrites seven source bytes. The machine loads both
  words before either store. The test checks that offset 18 gets the original
  byte at offset 9, even when the heap model leaves its value unspecified.
- **S** · The [checked copy](../../lib/_tests/native/bytes_level/bytes_level_copy_run_tests.hthr)
  moves two pointer words from offset 0 to 8. Selection rejects a stale
  scope, a missing source and a window with unreadable bytes. General
  `Copy` instructions still fail closed in the compiler.
- **S** · [`rounded_over`](../../lib/_tests/lang/ownership/owned_scratch_tests.hthr)
  has a one-byte array and a 4,092-byte array. After alignment, the
  adapter lends 4,112 bytes. Each array consumes two argument words and
  at most 4,096 bytes, so 262 words bound the scratch area at 524 KiB.
- **A** · The [framed call](../../lib/_tests/native/bytes_level/bytes_level_incoming_frame_tests.hthr)
  saves RDI in slot 0, spills RAX to slot 1 and protects the return address
  at slot 2. It reloads word 9 from slot 5, returns **90 with 56 bytes**
  and faults with **55**.
- **A** · The [pressure test](../../lib/_tests/native/bytes_level/bytes_level_incoming_pressure_tests.hthr)
  saves one value and spills another across two calls. It returns **50**
  with 48 bytes of stack and faults with 47. The placement proof charges
  **64 bytes** for the 40-byte frame plus a 24-byte call allowance.
  The 263rd argument is refused even when unused.
- **Scope** · The [CLI](../../crates/cli/src/owned.rs) reports which adapter
  bytes it certifies. Rust wrappers, linking, loading and Linux process
  startup are separate claims.

### Stack cost for a 262-word signature

The [C caller](../../crates/cli/tests/native_owned.rs) supplies all 262
words in both cases. The proof charges just the private slots used
below the return address. Both routines were checked on 2,048 inputs
each. The code sizes exclude process startup.

| Returned value | Earlier private copies | Now | Earlier code | Now |
|---|---:|---:|---:|---:|
| Word 9 | 3 slots | 1 slot (8 B) | 47 B | 27 B |
| Word 262 | 256 slots | 1 slot (8 B) | 4,074 B | 30 B |

### Certified stack below the return address

The unguarded adapter now checks the emitted frame and each call path.
All 83 owned entries got smaller certified bounds in the final regeneration.
The machine code for all 100 programs stayed identical to `3c1d90e90`.
These bounds exclude the caller’s argument area and process startup.

| Public entry | Routines | Earlier bound | Checked bound |
|---|---:|---:|---:|
| [`cc_solve`](../../crates/linked/generated/cc_solve.s) | 42 | 6,056 B | 536 B |
| [`cutsat_solve`](../../crates/linked/generated/cutsat_solve.s) | 68 | 5,648 B | 728 B |

## P1 · Calls, optimization and collections

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **W** · [Wide public calls](../../lib/_tests/native/bytes_level/bytes_level_sysv_many_tests.hthr) | Normalize narrow stack words in a private frame. [Indirect returns](../../lib/native/bytes_level/bytes_level_sysv_wide.hthr) can use all nine scalar result registers. | [C tests](../../crates/cli/tests/native_owned.rs) check destination bounds, register preservation and dirty high bits. [Runtime spans](../../examples/x86-native/wide_spans.hthr) accept full-width words on the stack. Nine-word examples passed 2,310 C calls. | Extend the planner to more permutations under register pressure. |
| **V** · [One width per local](../../issues/bytes-level-single-width-locals.md) | [Destructive shifts](../../lib/_tests/native/bytes_level/bytes_level_slots_tests.hthr) preserve the independent bit, byte and word results. | [Scalar execution and depth](../../lib/native/bytes_level/bytes_level_resolve_sound.hthr) agree with the reference for every program. | [Mixed and compact frames](../../lib/native/bytes_level/bytes_level_native_frame.hthr) share one native proof across public entries, guarded calls and arena allocation. [Compact checks, slots and replay](../../lib/native/bytes_level/bytes_level_agree.hthr) share the full local id index. Word writes replace only the destination row. [Tests](../../lib/_tests/native/bytes_level/bytes_level_slots_lower_tests.hthr) cover a compact caller and a mixed callee. [Placed and guarded routines](../../lib/native/bytes_level/bytes_level_words_lower.hthr) lower directly from scalar locals with [equal stack bounds](../../lib/native/bytes_level/bytes_level_words_peak_sound.hthr). [Per-local slot plans](../../lib/native/bytes_level/bytes_level_slots.hthr) share the optimizer’s [width analysis](../../lib/native/bytes_level/bytes_level_demands.hthr). [Completeness](../../lib/native/bytes_level/bytes_level_demands_sound.hthr) and [exact indexing](../../lib/native/bytes_level/bytes_level_slots_check.hthr) eliminate the uniform fallback. The mixed loop uses 8 slots, down from 18. [Explicit reads](../../lib/native/bytes_level/bytes_level_casts.hthr) cover word boundaries and adjacent right shifts. [Whole-pass equivalence](../../lib/native/bytes_level/bytes_level_casts_sound.hthr) preserves FunctionIR results, buffers and definedness. [Loads and stores](../../lib/native/bytes_level/bytes_level_views.hthr) use words at every access size. [Translation](../../lib/native/bytes_level/bytes_level_from_function_ir_sound.hthr) and [forwarding](../../lib/native/bytes_level/bytes_level_replay.hthr) prove the explicit conversions. |
| **P** · [Generic replay stages](../../crates/cli/src/owned/staged.rs) | Both solvers certify. Corrupting a loop survivor fails at the affected round. | [Replay](../../lib/native/bytes_level/bytes_level_replay.hthr) checks each round. The CLI still spells out individual stages. | Reorder two legal passes using one reusable proof format, with no new Rust cases. |
| **F** · [Facts across calls](../../lib/native/bytes_level/bytes_level_specialize.hthr) | A checked argument fact can specialize one call. | Other callers retain the general routine. Passing a slice bound into a loop is the next case. | Prove the loop can omit one length check. Keep the check for arbitrary slices. |
| **M** · [Cost baselines](native-benchmarking.md) | `scripts/bench-native --check` compares linked runs to a snapshot. | The [performance harness](../../perf/README.md) and native benchmarks cover different costs. | Measure a lookup, scanner, solver and allocator together. Separate compile, proof, memory and runtime costs. |
| **G** · [Growable storage](../../lib/native/data/poly_arena_containers_native.hthr) | Arena vectors double capacity and copy live words. | [Copy proofs and runs](../../lib/_tests/native/poly_arena_containers_tests.hthr) cover the demo inside one slab. | Expose reserve, push and read. Prove two growths preserve values and define failure on exhaustion. |
| **C** · [Map refinement](../../lib/native/data/poly_soa_containers_native.hthr) | Typed lookup, insertion and removal run on full-width keys and values. | The distance, key and value arrays use caller storage. Their relation to the [abstract map](../../lib/std/data/robin_hood.hthr) needs a proof. | Prove lookup for every valid state, then replacement and backward-shift deletion. |
| **H** · [Growable map test](../../lib/_tests/native/poly_arena_containers_tests.hthr) | The arena demo rehashes colliding keys through repeated growth. | It packs one byte each for key and value and reserves key zero. | Combine G and C. Prove rehash preserves all bindings. Test zero, keys above 255, deletion and exhaustion. |

## P2 · Measured plan selection

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **O** · [Plan selection](performance-modeling-showcase.md) | A CPU model estimates costs. The proof checker validates the chosen plan. | Predictions alone cannot establish a speedup across working sets. | Compare schedules and register plans against M. Report runtime, code size and checking cost separately. |

## Dependency graph

Solid arrows mark required inputs. Dotted arrows indicate a useful order or
a test case. For example, **G + C** are required for **H**, and **A** makes
wider map signatures easier to support.

```mermaid
flowchart LR
    R["R · Source reflection"] --> T["T · Source to public symbol"]
    S["S · System V shim"] --> T
    S --> W["W · Wide public calls"]
    A["A · Stack arguments"] --> W
    B["B · One backend"] -.-> V["V · One width per local"]
    P["P · Generic replay stages"] -.-> F["F · Facts across calls"]
    M["M · Cost baselines"] --> O["O · Measured plan selection"]
    F -.-> O
    G["G · Growable storage"] --> H["H · Growable map test"]
    C["C · Map refinement"] --> H
    C -.-> F
    A -.-> H
    classDef first stroke-width:3px
    class R,S,T,B,A first
```

## Backend migration

The [word export theorem](../../lib/native/bytes_level/bytes_level_from_function_ir_export.hthr)
and [SHA-512 T1 certificate](../../lib/_tests/native/bytes_level/bytes_level_from_function_ir_export_tests.hthr)
cover all six input words at the internal label. The proof checks completion,
optimizer replay, planning, lowering, bytes and entry offset **80**.

| T1 including two helpers | Code | Certified stack bound |
|---|---:|---:|
| Legacy baseline | 221 B | 80 B |
| [Shared compiler](../../crates/linked/generated/sha512_t1.s) with checked frame sizes | 215 B | 80 B |
| Same shared bytes with the general stop bound | 215 B | 184 B |

### Runtime programs

These measurements compare the assembly at `0673e89e8` with the
[generated programs](../../crates/linked/generated/). The 17 programs
shrank from **54,984 to 47,451 bytes** (13.7%). The table shows the
largest programs and the initializer, which grew. Stack bounds include
callees. Code size alone does not establish a speedup.

| Program | Previous bytes | Shared bytes | Previous stack | Shared stack |
|---|---:|---:|---:|---:|
| `scan_token` including three extra labels | 11,036 | 10,181 | 168 B | 176 B |
| `scan_tokens` | 13,813 | 12,361 | 376 B | 344 B |
| `sha256_compress` | 8,132 | 6,460 | 352 B | 240 B |
| `sha256_init` | 1,227 | 1,468 | 168 B | 56 B |
| `sha256_update` | 8,897 | 7,590 | 552 B | 344 B |
| `sha256_finish` | 9,492 | 7,384 | 488 B | 336 B |

The [execution check](../../scripts/bytes-level-crosscheck) matched
919,809 calls across all 20 public labels, including the scanner's three
additional entries. It checked both the status and the complete writable
buffers, with canaries around the buffers. It also checked the scalar rounds against
independent formulas and 1,027 streamed digests against `hashlib.sha256`.
The kernel checks the symbolic contracts separately.

### Migration checks

- [x] [Stage fit proofs](../../lib/_tests/native/bytes_level/bytes_level_from_function_ir_staged_tests.hthr) for `Sha256::init`, `Sha256::compress`, `Sha256::update`, `Sha256::finish`, `scan_token` and `List::scan_tokens`. The compiler groups long store sequences by the size of each branch. Each [join](../../lib/native/bytes_level/bytes_level_from_function_ir_staged.hthr) preserves both subproofs and the conditional permissions. The kernel checks the two halves of the SHA round table separately and rebuilds scanner permissions in groups of up to four routines.
- [x] Select word programs by [instruction and call shape](../../lib/native/bytes_level/bytes_level_word_complete.hthr). Certify each emission and the combined stack bound. Check [initialized local values](../../lib/native/function_ir/function_ir_initialized.hthr) in the optimized program so its result is determined.
- [x] Prove [writer completion](../../lib/native/bytes_level/bytes_level_guarded_complete.hthr) and [executable equivalence](../../lib/native/function_ir/function_ir_determinate_program.hthr) over the entire buffer file for `copy_span`, `copy_window`, `raise_span` and `List::raise_letters`.
- [x] Preserve the scanner’s three extra labels. Check read and write completion on the actual optimized program, including the permissions remaining after pruning.
- [x] [Split long checks](../../crates/cli/src/native/verified/translation.rs) and [validate live names by index](../../lib/native/bytes_level/bytes_level_indexed_valid.hthr) for the scanner and SHA round table.
- [ ] Compare refusal cases and throughput on the same inputs. Check stack bounds separately from timing.
- [x] Switch all 20 rows in [EXPORTS.tsv](../../crates/linked/generated/EXPORTS.tsv).
- [x] Keep the direct [FunctionIR compiler](../../lib/native/function_ir/reference/README.md) in six explicit test and comparison modules. Check that the [production manifest](../../crates/cli/src/native/support.rs) imports none of them.
- [x] Route `Prog::links` through shared lowering, including manual ELF placements and zero-trip loops.

### Reproduce on x86-64 Linux

```sh
scripts/linked --check
scripts/bytes-level-crosscheck 0673e89e8
scripts/bytes-level-compare
```

The cross-check links and executes both versions. Use a trusted local
revision. The last command reconstructs legacy plans for a
routine-by-routine comparison. The old compiler cannot place the optimized
`sha256_init`, `sha256_update` or `scan_tokens`. The report labels the
original-source baseline for those three. Its byte counts can differ from
the previously published assembly in the table.

The two build scripts share one key for the runtime compiler, support
library, source imports, export row, additional labels and optimization
flag. The comparison can read a checked certificate from `scripts/linked`.
Only `scripts/linked` can publish assembly to that cache, after checking
that the inputs stayed unchanged. Set `HEATHER_LINKED_JOBS` to limit
concurrent compiler processes.

## Shared interfaces

- **R + S + T** agree on the argument, mutation and result layout. Coordinate
  changes to [certificate generation](../../crates/cli/src/owned.rs) with **P**.
- **S + A** share stack offsets and room accounting. **A + B** coordinate
  changes to call lowering. **V** can test zero-trip loops independently.
- **G + C** agree on storage ownership, capacity and failure semantics.
  **H** is one compiler workload alongside the scanner, solvers and arena demos.
- **Integration** uses `scripts/linked`, `scripts/linked --check` and the
  [relevant tests](../../CLAUDE.md) on the combined tree. Update the
  [research map](../research-tree-map.md) with the exact claim and limits.
