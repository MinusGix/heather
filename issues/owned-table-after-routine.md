---
title: Constant tables after the routine, read by LEA to a checked label
status: open
labels: [native,x86,optimizer,perf]
area: heather-in-heather
created: 2026-12-18
updated: 2026-12-18
---

A constant table read (`Stmt::Table`, `TableRead`) in an `owned fn` is
laid out in place (`table_read_prog`, `lib/std/arch/x86_64/x86_64_stack_runs.hthr`):
`lea r,[rip+5]; jmp past; <entries>; mov r,[r+i*8]`. In a loop every read
takes a jump over its own data, and the data sits in the loop's code
(`examples/owned-native/matchers.hthr` `ident_run`: two reads per byte,
2714 bytes of code). Wanted: entries after the routine, read through
`lea r,[rip+disp32]`, the base hoisted out of the loop where the plan
allows ([[rt-fixed-arrays-and-tables]]'s first layout).

## Why in place today

A construct's proof sees only the program emitted up to it
(`out.prog.Within(site.program)`), so an inline table needs no premise about
bytes placed later (`Site::moves_table_read`). A table after the routine
needs one, and threading a new premise beside `laid` reaches 237 theorems.

## Design

- A new `Asm` item `LeaTable(dest, label, entries)`: a 7-byte `LEA` whose
  displacement is the label's. `Prog::laid_out` (and `LabelTable::checked`,
  with its soundness) also checks that the label names an item that is
  `table_piece(entries)` and is unique. `laid` then gives the read its table:
  a lemma from `laid_out` and `asm_back(program, k) = At(_, _, LeaTable(d, L, E))`
  to the table item at `labels(L)`, then `Stack::table_word_at` as now.
- The label is a function of the entries (an injective encoding above the
  emitter's name range), so the emitter needs no new state; a collision fails
  `laid_out` and refuses, never miscompiles.
- `Program::lower` appends each distinct table after the last routine, and
  its composition proof gains one `within_step` per table.
- Hoisting the base out of the loop is a second step (a register holding a
  code address across the loop; the file has no such holding yet).

## Cost

The item reaches `lib/std/arch/x86_64` (`x86_64_asm`, `x86_64_asm_runs`,
`x86_64_asm_table`, `x86_64_layout`, `x86_64_shorten*`, `x86_64_stack_runs`),
`lib/c0`, `lib/native/perf/x86_64_cost`/`_ct`, `lib/std/os/linux/linux_x86_64_wp`,
and the Rust mirrors (`crates/cli/src/native/labels.rs`, `verified.rs`,
`export_k0.rs`, `lift_obj.rs`). Every native and ownership module then
re-elaborates cold, which on a 15 GB box needs the build planner fixed first
([[build-planner-tactic-cycle]]). Several sessions; not started (2026-12-18).
Coordinate with the chunked layout of tables past 256 entries
(`table_chunks`/`table_pieces`, branch claude/epic-darwin-1k89i2).
