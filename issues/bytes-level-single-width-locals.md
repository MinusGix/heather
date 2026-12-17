---
title: bytes_level: simplify Locals from FunctionIR's width-indexed Valuation to single-width word values
status: closed
labels: [native,bytes-level,ownership,cleanup]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-17
---

**Resolved.** [Default execution and call depth](../lib/native/bytes_level/bytes_level.hthr)
use scalar locals on every program. The [reference evaluator](../lib/native/bytes_level/bytes_level_views.hthr)
specifies the independent observations inherited from FunctionIR.

## Memory accesses

The view fields from [[bytes-level-access-view]] have been removed.
`Load(bytes, output, place)` produces a zero-extended word.
`Store(bytes, place, value)` writes the low bytes of a word.
Both use `width_ok` for 1, 2, 4 or 8 bytes. Word and reference kinds,
bounds and write permission still matter.

```text
WideLoad(4)       address → Load(4) → Resize(64 → 32) → result
WideStore(4)      value → Resize(32 → 64) → Store(4)
live store result address → Load(4) → Resize(64 → 32) → result
```

The [translation proof](../lib/native/bytes_level/bytes_level_from_function_ir_sound.hthr)
uses the two ids already reserved per node. The first holds the address.
The second holds the transfer word. The [replayer](../lib/native/bytes_level/bytes_level_replay.hthr)
checks the temporary in a proposed narrow forward is dead. Truncation
followed by extension reconstructs exactly what the reload would return.

## Default execution and explicit reads

[`Program::resolve`](../lib/native/bytes_level/bytes_level_resolve.hthr)
prepares each routine independently. A caller and its callee can use
different layouts because arguments and results cross the boundary as
words or references. Both layouts share the execution and depth proofs.

```text
                       routine
                          │
             can one word per id suffice?
                  yes ┌───┴───┐ no
                      ▼       ▼
            WordLocals       SlotLocals
              id → word       id → slots for its reads
                      │       │
                      ▼       ▼
              scalar execution and peak
```

The scalar evaluator and optimizer share [width analysis](../lib/native/bytes_level/bytes_level_demands.hthr).
It starts with observable results and unconditional reads, including
division checks on dead outputs. For each requested width of an id, the
analysis adds the corresponding operands of every producer of that id.
Both arms of a branch contribute. A move passes a width backwards, while
a resize asks for its declared input width. Repeated requests share a slot.

In the [mixed loop](../lib/_tests/native/bytes_level/bytes_level_slots_tests.hthr)
a byte read of id 4 flows back through a move to id 3. The branch and
the loop state also read id 3. Across the six ids, the new plan uses
eight scalar slots where the uniform plan used 18.

| Id | Use | Widths in bits |
| --- | --- | --- |
| 0 | Loop input | 64 |
| 1, 2 | Routine results | 64 each |
| 3 | Shift in place, branch and loop state | 1, 8, 64 |
| 4 | Input to a resize | 8 |
| 5 | Second value carried out of the loop | 64 |

### Why the per-local plan always suffices

Every new read has an id from a root or a node input. Its width is either
a root width or a fixed operand width, possibly propagated through a chain
of producers. The [analysis](../lib/native/bytes_level/bytes_level_demands.hthr)
counts these possibilities without building the product.

```text
R = number of root reads
N = number of computation nodes
I = number of node inputs
possible pairs ≤ (R + N) × (R + I)
```

The [fixed-point proof](../lib/native/bytes_level/bytes_level_demands_sound.hthr)
shows that a changing round adds at least one fresh pair. One more round
than the bound suffices to detect stability. Since each update only
prepends new pairs, equal lengths mean every producer was checked against
the same set. The result contains all roots and their transitive demands.
Any closed set containing the roots includes that result. This minimality
is relative to the static rules, which include both arms of a branch.

The [shared index](../lib/native/bytes_level/bytes_level_agree.hthr) inserts
widths in a `NatMap` before converting to the table used by the proofs.
Compact checks, mixed slots and optimizer replay all keep the full local id.
The [large-id regression](../lib/_tests/native/bytes_level/bytes_level_slots_tests.hthr)
checks both sides of 2⁶⁴. The [loop optimizer](../lib/native/bytes_level/bytes_level_licm.hthr)
updates the same kind of map incrementally as it propagates demands.
[`Routine::slot_plan_complete`](../lib/native/bytes_level/bytes_level_slots_check.hthr)
proves that `accepts_slots` holds for every inferred table. Dropping the
8-bit slot for id 3 in the example still fails the independent check.
Execution uses the inferred table directly and no longer needs a uniform layout.

### Reading the slots

Each definition reads all its operands from the frame before the write.
The [mixed loop test](../lib/_tests/native/bytes_level/bytes_level_slots_tests.hthr)
overwrites 272 with a right shift by four. The word result is 17, the
byte result is 1 and the branch bit is 0. Taking the low bit of 17 would
wrongly repeat the loop. Division checks use the declared width once.
Widths above 64 use consecutive words and have a round-trip proof.

[Slot writes](../lib/native/bytes_level/bytes_level_slots.hthr) replace only
the destination row. Missing rows read as zero. Stores and copies preserve
all rows, and binding a reference preserves even the word row at the same
id. The [proof](../lib/native/bytes_level/bytes_level_slots_sound.hthr)
uses the destination of a load or syscall to carry every other row through
the step unchanged.

[`resolved_calls` and `resolved_peaks`](../lib/native/bytes_level/bytes_level_resolve_sound.hthr)
prove equality to the specification for every entry and fuel, including
short calls, missing routines, stuck runs and exits.

The [FunctionIR preparation pass](../lib/native/bytes_level/bytes_level_casts.hthr)
uses fresh ids for narrow reads. It tracks whole words across calls and
loop boundaries, forgets shadowed ids and intersects facts at branches.
The conversions precede division checks and comparisons. A store can
narrow its value while keeping the same id as a full-width index.
The [two-read example](../lib/_tests/native/bytes_level/bytes_level_casts_tests.hthr)
needs both results of a right shift. A cast on the result would lose one.

```text
id 0 = 256
  ├─ shift right 4 at 64 bits ─────────────────── id 1 = 16
  └─ truncate to 8 bits → id 3 = 0
         └─ shift right 4 at 8 bits → id 4 = 0
                └─ extend to 64 bits ──────────── id 2 = 0
```

[`translate_words_same`](../lib/native/bytes_level/bytes_level_casts_sound.hthr)
shows that whenever the rewritten functions translate, `translate_words`
returns a `ScalarProgram` with the same answers and call depths.
`translate_direct` still requests a compact layout. `both_same` proves
the example for every input.

## Whole-pass equivalence

[`explicit_program_same`](../lib/native/bytes_level/bytes_level_casts_sound.hthr)
compares the original FunctionIR program with the result of mapping
`explicit_reads` over every function. It proves equal primary and secondary
results, final buffers and definedness for every input, even when a check
fails. Translation and scalar width certification remain separate steps.

```text
original FunctionIR ─────── explicit_reads ──────▶ rewritten FunctionIR
        │                                                │
    program_run                                      program_run
        │                                                │
        ▼                                                ▼
  result, rest, buffers   ═══════════════════   result, rest, buffers
  program_run_defined     ═══════════════════   program_run_defined
```

The [freshness proof](../lib/native/bytes_level/bytes_level_casts_fresh.hthr)
bounds every original id below the first temporary.
[Instruction lists](../lib/native/bytes_level/bytes_level_casts_nodes.hthr)
preserve agreement below that bound at every width. The source tracks
which ids can be read by resizing a 64-bit word.
[Loop passes](../lib/native/bytes_level/bytes_level_casts_loops.hthr)
start with fresh locals and compare the exit bit and carried words at
each iteration. The [region proof](../lib/native/bytes_level/bytes_level_casts_regions.hthr)
composes these facts through both arms of a branch and all nested regions.

A short return or loop state leaves unmatched destinations untouched.
The pass starts tracking those destinations at scope entry, when they
are words. An intervening write can remove that fact. For example, if
a zero-trip loop leaves id 1 above untouched, reading it at 8 bits must
still give 0. Treating the loop as a guaranteed word write would give 16.

## Native lowering with mixed frames

The [native proof](../lib/native/bytes_level/bytes_level_words_lower.hthr)
uses the public `run` and `run_peak` directly. Each call dispatches to
the [same frame](../lib/native/bytes_level/bytes_level_native_frame.hthr)
for both. The caller needs the callee's answers and depth, regardless of
how the callee stores its locals.

```text
                        source routine
                   ┌──────────┴──────────┐
              compact frame          mixed frame
                word per id         slots per id
                   │                     │
             word_return            slot_return
             word_stopped           slot_stopped
                   └──────────┬──────────┘
                    shared call induction
                    ┌─────────┴──────────┐
               fixed placement      guarded stack
```

The [mixed proof](../lib/native/bytes_level/bytes_level_slots_frame.hthr)
uses the actual slot for each live width. The emitter also demands
equations for computations whose results have no slots, and the calling
convention describes even unused arguments. A proof witness for this
activation supplies those missing observations. The body simulation
uses the same scalar callbacks for all callees. No execution or depth
comparison for the whole program is needed.

In the [placement regression](../lib/_tests/native/bytes_level/bytes_level_slots_lower_tests.hthr)
the two arms define id 4 at different widths. The byte arm shifts 16
right by four and gets 1. The word arm shifts 272 and gets 17. Both
arms return a word. The program fails the compact check and earns
the machine theorem with a checked placement. Lowering can still refuse
a program when a requested operand has no suitable machine register.

## How the compact proof fits together

For routines `[a, b, c]` the compiler generates one theorem for each
suffix. Each application of `width_cons` checks only its head and cites
the previously checked tail. The empty tail is true by reduction.

```text
check c + []       → widths_2  [c]
check b + widths_2 → widths_1  [b, c]
check a + widths_1 → widths_0  [a, b, c]
                          │
translation ──────────────┴─→ WordProgram ──→ compact frames ─┐
          └─────────────────→ resolve each routine if mixed ─┤
                                                             │
placement + code + room table ───────────────────────────────┤
                                                             ▼
                                                 Program::PlacedTracks
                                                    │             │
                                                 entry 0       entry 1
```

The [certificate generator](../crates/cli/src/native/verified/shared.rs)
emits one machine proof for the program. Every [public entry](../lib/native/bytes_level/bytes_level_from_function_ir_entry.hthr)
consumes it at the same code and room table. [Emission](../lib/native/bytes_level/bytes_level_emission.hthr)
supplies routine facts to the shared induction. The [guarded and arena contracts](../lib/native/bytes_level/bytes_level_routines.hthr)
also use scalar frames. The reference semantics still serves the optimizer,
FunctionIR translation and the proof for missing observations in mixed frames.

The [machine theorem](../lib/native/bytes_level/bytes_level_words_lower.hthr)
applies to every entry, fuel and answerable world under the original
calling conditions. A stuck run keeps the existing vacuous claim.
The [direct leaf proof](../lib/native/bytes_level/bytes_level_words_leaf.hthr)
also works independently of whole-run equivalence. It reads the final
scalar locals to assign one word to each register id, using the address
for references. Freshness keeps earlier values available. For example,
the leaf `Const(8, 0, 255)` followed by `SignResize(8, 64, 1, 0)` leaves
`0x00000000000000ff` at id 0 and `0xffffffffffffffff` at id 1.

For the [loop and call regression](../lib/_tests/native/bytes_level/bytes_level_words_tests.hthr),
id 2 is the loop parameter and id 4 holds the comparison result.

```text
pass 1    id 2 = 0    id 4 = 0    Again [1]
pass 2    id 2 = 1    id 4 = 1    Leave [1]
caller    id 5 = 1    call(1, ref) → (ref, 1) → ids 6 and 7
```

Each pass uses its own register assignment. The condition stays fixed
within one pass. With no fuel left at the first `Again`, the
[stop proof](../lib/native/bytes_level/bytes_level_words_stop.hthr)
ends there. A placed export has the same stack allowance at every depth.
Its [call proof](../lib/native/bytes_level/bytes_level_words_return.hthr)
uses decreasing fuel to cover nested calls.

## Guarded stack accounting

[Scalar peak calculation](../lib/native/bytes_level/bytes_level_words_peak.hthr)
follows the actual branch and the values passed to each iteration.
A call counts as soon as its arguments have been read, even if the
callee exhausts its fuel or exits. A stopped prefix has no suffix.

```text
downh(1)                 depth below entry
  ├─ inc(1) returns              1
  └─ downh(0) returns            1
                             max = 1
stop_rooms(downh, 1)           320 bytes
```

The [guard regression](../lib/_tests/native/bytes_level/bytes_level_guard_tests.hthr)
shows why the table matters. The guard for the recursive call checks an
entry allowance that includes space for `inc`, even when the input is
zero. With 272 bytes it stops. With 320 bytes it returns.

[Guarded lowering](../lib/native/bytes_level/bytes_level_words_lower.hthr)
derives the machine claim from scalar runs at this depth. The
[comparison proof](../lib/native/bytes_level/bytes_level_words_peak_sound.hthr)
independently shows that the scalar and original calculations select the
same room for any entry, fuel, arguments, heap and I/O world.

## Related
- [[bytes-level-access-view]]
- [[bytes-level-translation]]
- [[bytes-level-passes]]

## Log

- 2026-12-15: The immediate zero-trip disagreement is resolved in [[bytes-level-loop-zero-copy-widths]]. The broader simplification remains. Move still copies all widths and the initialized-widths certificate for FunctionIR optimization checks reads at the chosen widths.
- 2026-12-16: Program::packed_runs in bytes_level_packed proves run equality for all fuel, entries, arguments, memory and I/O when the live-width check passes. The proof projects each Compute result to one word and emits no extra code. Replacing the interpreter valuation itself remains open.
- 2026-12-16: [WordLocals](../lib/native/bytes_level/bytes_level_words.hthr) stores one u64 per id. [Program::as_words](../lib/native/bytes_level/bytes_level_widths.hthr) infers live rows and checks them. [Program::words_same](../lib/native/bytes_level/bytes_level_words_sound.hthr) proves whole-run equality for checked programs. The [tests](../lib/_tests/native/bytes_level/bytes_level_words_tests.hthr) cover both orders of narrowing a shift and an explicit cast at a translated loop exit. The cast lemma needs a canonical source and leaves the temporary out of its observations. The pass does not pick scratch ids or rewrite arbitrary mixed uses. Next migrate the producers that need casts and move the default interpreter and lowering proofs over before retiring the memory view fields.
- 2026-12-16: Evaluating `translate_program(fs).map(λ p => p.explicit_widths())` on the 17 runtime programs in `crates/linked/generated/EXPORTS.tsv` returned `Some(True)` for all 17 before optimization. Treat this as a survey. The single `refl` proof for `scan_token` exceeded kernel fuel. Split large certificates by routine and reuse the staged translation before using this as a gate.
- 2026-12-16: [Runtime certificate generation](../crates/cli/src/native/verified/shared.rs) now stages the width check on the actual translated routines. All 17 linked runtime programs earned the scalar machine theorem across 198 routine rows, including 39 for `scan_token` and 47 for `scan_tokens`. All assembly files matched byte for byte. The linked-export test requires the theorem and a width check per emitted routine. The direct leaf theorem covers scalar execution through fused instruction emission. Branches, loops and calls still use whole-program equivalence, and the default evaluator and memory view fields remain in place.
- 2026-12-16: Placed programs now derive return, exit and fuel-exhaustion claims directly from scalar runs. Both evaluators supply the same checked routine facts to the emitter. The guarded theorem still transfers the original peak bound by equivalence.
- 2026-12-16: Guarded and placed programs now share the scalar call-depth induction. `WordProgram::lower_tracks` covers guard stops and `lower_tracks_at` rules them out with sufficient room. `peaks_same` and `room_same` verify compatibility separately. The original evaluator remains available for programs without width certificates.
- 2026-12-16: The default run and peak use scalar locals on checked widths. The reference semantics still covers unresolved programs. FunctionIR producers can use `explicit_reads` and `translate_words` to make word-boundary reads and adjacent logical right shifts explicit. The memory access fields and full traversal proof remain open.
- 2026-12-16: [`explicit_program_same`](../lib/native/bytes_level/bytes_level_casts_sound.hthr) proves the entire FunctionIR conversion preserves execution and definedness. Short returns and zero-trip loops now preserve prior width views.
- 2026-12-16: Removed memory view fields from both evaluators, the planner, staged certificates and lowering. The [four-byte swap](../lib/_tests/native/bytes_level/bytes_level_from_function_ir_tests.hthr) passes width inference with a live store result. [Forwarding tests](../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr) cover high bits, scalar eligibility and rejection of a live temporary. Programs with unresolved operand widths still use the reference evaluator. All 17 runtime exports produced byte-identical assembly with 198 checked routine widths.
- 2026-12-16: Removed the reference fallback. Both public entry points resolve each routine to scalar locals, with unconditional proofs of equal answers and depth. The direct lowering certificate still checks for one word per source id.
- 2026-12-16: Specialized mixed routines per local and proved equivalence to the uniform scalar plan. The optimizer and evaluator share one width analysis and check its results independently.
- 2026-12-16: Proved completeness and minimality of the shared analysis and exact indexing for all local ids. Removed the uniform scalar layout, its staged representation and the runtime choice between slot plans.
- 2026-12-17: [Mixed frames](../lib/native/bytes_level/bytes_level_slots_frame.hthr) now supply native return and stop facts. Compact and mixed routines share the call and stack induction. [Regressions](../lib/_tests/native/bytes_level/bytes_level_slots_lower_tests.hthr) check an actual placement and a guarded recursive program. Runtime certificates use the resolved program when the compact check fails.
- 2026-12-17: Public entries consume the scalar machine certificate. Guarded and arena contracts use the shared scalar induction. Removed the parallel machine induction. Compact checks and mixed slots now share exact indexing, and slot writes preserve unrelated rows.
