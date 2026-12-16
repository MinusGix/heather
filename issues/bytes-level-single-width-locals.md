---
title: bytes_level: simplify Locals from FunctionIR's width-indexed Valuation to single-width word values
status: open
labels: [native,bytes-level,ownership,cleanup]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-16
---

In the [reference evaluator](../lib/native/bytes_level/bytes_level_views.hthr),
`Locals` stores word variables in
`FunctionIR`'s width-indexed `Valuation()` (`(w: Nat) → Nat → BitVec(w)`), where
a single variable id carries independent views at every width. Because the
lowering holds each id at one concrete register kind (`Word` or `Narrow(32)`),
`Instr::Load` and `Instr::Store` had to gain explicit `view` width fields
([[bytes-level-access-view]]) and `view_word`/`view_ok` checks to bridge
between multi-width valuations and single-kind registers.

## Why this is a wart

- Every `bytes_level` pass, replayer move, and lowering lemma has to thread
  `view` width tags and `view_word_agrees` reasoning even though every
  well-typed `owned fn` and `FunctionIR` variable has a single concrete width
  at its definition site.
- Once `FunctionIR`'s old buffer/lowering half is retired and `bytes_level` is
  the single canonical IR ([[bytes-level-translation]], [[bytes-level-passes]]),
  carrying `FunctionIR`'s multi-width `Valuation` inside `Locals` is pure
  historical scaffolding.

## Wanted

Represent word locals in `bytes_level` by a single width per id (e.g.
`WordKind(w)` on `Typed` or canonical zero-extended 64-bit words paired with
explicit `Resize` nodes), removing `view` from `Instr::Load`/`Instr::Store` and
retiring `view_word`/`view_ok` once the `FunctionIR` lowering cutover is
complete.

## Default execution and explicit reads

[The public entry points](../lib/native/bytes_level/bytes_level.hthr) use
the same width check for answers and peak depth. `run_eq_views` and
`peak_eq_views` cover arbitrary input programs, including unresolved
reads, stuck calls and missing entries.

```text
                 p.explicit_widths()
                    /           \
                 true           false
                  |               |
        word_calls, word_peaks    run_views, peak_views
                  |               |
                  +-------+-------+
                          |
             same answer and peak as the reference
```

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

`translate_words` returns a checked program only if the actual translated
rows pass. `both_same` proves the translated example for every input.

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

## How the staged proof fits together

For routines `[a, b, c]` the compiler generates one theorem for each
suffix. Each application of `width_cons` checks only its head and cites
the previously checked tail. The empty tail is true by reduction.

```text
check c + []       → widths_2  [c]
check b + widths_2 → widths_1  [b, c]
check a + widths_1 → widths_0  [a, b, c]
                          │
translation ──────────────┴─→ WordProgram
                                  │ word_run
                         ┌────────┴────────┐
                       Done          Going / Exited
                         │                 │
                     word_facts         word_stop
                         │                 │
                    RoutineFacts    RoutineStopFacts
                         └────────┬────────┘
placement + stack table ─→ placed_word_tracks ─→ scalar machine theorem
```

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
- 2026-12-16: [`explicit_program_same`](../lib/native/bytes_level/bytes_level_casts_sound.hthr) proves the entire FunctionIR conversion preserves execution and definedness. Short returns and zero-trip loops now preserve prior width views. Removing the memory access view fields remains open.
