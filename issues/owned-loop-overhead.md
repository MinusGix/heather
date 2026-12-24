---
title: Per-iteration overhead in compiled loops (runtime fn translation, owned flags and joins)
status: closed
labels: [native,optimizer,ownership,perf]
area: heather-in-heather
created: 2026-12-18
updated: 2026-12-24
---

Per-iteration overhead in compiled loops. The starting evidence was
`crates/linked/generated/count_newlines.s` (about 20 instructions per
byte). That file is a `runtime fn` in `EXPORTS.tsv`, compiled by
`compile-x86` through the FunctionIR translation
(`bytes_level_from_function_ir*`, `bytes_level_counted.hthr`). It is not
the `owned fn` pipeline. The same loop written as an `owned fn` already
compiles to a rotated 7-instruction loop:

```
count_nl:  xor rcx,rcx; xor rdx,rdx; jmp G
L:         movzx r8,byte [rdi+rcx]; cmp r8,0xa; jne N
           add rdx,1; jmp N          ; jump to the next instruction (7)
N:         add rcx,1
G:         cmp rcx,rsi; jb L
```

## Where each item of the count_newlines listing comes from

| # | Overhead | `runtime fn` (compile-x86) | `owned fn` (compile-owned) |
|---|---|---|---|
| 1 | 2^64 pass counter (`movabs r9,-1`, `add r9,-1; test; jne`) | FunctionIR's bounded loop, kept by the translation's counted loop (`CountedPass`, `bytes_level_counted.hthr`) | absent: the measure is the certificate's fuel, never a register |
| 2 | continue/exit flag in a register (`mov r10d,1; cmp r10,1`) | FunctionIR loop step's flag word (`b+9`, `bytes_level_count_newlines.hthr` `next_fields`/`stop`) | absent for the loop. A compound test (`a && b`, `a \|\| b`) in an `if` is materialized as a 0/1 flag by reflection (`reflect_branch_with`, `MatMode::MAny`), then re-tested with `cmp flag,1` |
| 3 | `sete; test; je` | the translated `Equal` bit kept as a word | direct `cmp; jcc` for a plain test. The flag of (2) is the owned form: cmov or setcc into a word, then `cmp r,1; jne` |
| 4 | second bounds check before the load | `byte_within` guarded read under the loop guard | absent: `s[i]` under `i < s.len_u64()` is an unchecked load ([[owned-u64-indexing-auto-bounds]]). A guarded write and read of one unproven index test twice (`fenwick_add`) |
| 5 | `shl 56; shr 56` after `movzx` | the translation's `Resize(64, 8, …)` of the byte | absent |
| 6 | loop-invariant `mov eax,10` | the translation's `Const(8, …, 10)` per pass | absent for `x == k` and `x < k`. `k < x` (also `x <= k`, placed as `!(k < x)`) loads `k` into a register (`mov r9d,0x7a; cmp r9,rdx`): a comparison's left operand is hard (`node_hard`, `File::compare_test_cmp`) |
| 7 | jumps to the next instruction; the body twice | `emit_branch_by`'s `jmp join` over an empty else arm; the residual copy of the scan step (`bytes_level_count_newlines.hthr`) | the `jmp join` over an empty else arm remains (`count_nl`, `fenwick_add`, about 60 linked kernels). The body is not duplicated |

Measured on master fc19428 with `heather native owned --asm` over probes
(`ident_len`, `word_len`, `fast_scan`, `sum64`, `count_nl`).

## Table walks (`examples/owned-native/matchers.hthr` `ident_run`)

A `for` over a byte table read through a constant table (`Stmt::Table`)
adds, per byte:

- `movzx r8, byte [..]` then `shl r8,56; shr r8,56` (item 5 is not
  runtime-only: a byte that indexes a table is narrowed again);
- each table read `lea r9,[rip+5]; jmp past_table; <entries>; mov r9,[r9+r8*8]`
  (`table_read_prog`), so every read takes a jump over its own inline
  data (twice per byte in `ident_run`);
- a guard `cmp rcx,0x20; jae` on the words index, then the mask
  `shl rcx,59; shr rcx,59` that the guard already makes an identity;
- `jmp` to the next instruction.

## Next, by value

1. Tables placed after the routine ([[owned-table-after-routine]]), read through `lea r,[rip+disp32]` with
   the base hoisted out of the loop ([[rt-fixed-arrays-and-tables]]'s
   original layout): no taken jump per read.
2. Turn branches pruned by replay, so `sink_flag_tests` also removes a
   flag test that ends a pass (`if !(a && b) { break; }`); the sink itself
   landed for tests inside a pass (`docs/native/perf-and-optimizer-next-areas.md` §3.1).
3. A swapped compare for a constant on the left (`cmp x, k` on `BE`/`LE`).
4. A gated "no else" branch form without the `jmp join`.
5. A narrowing or mask a fact makes an identity (`movzx` then `shl 56; shr 56`; a mask under its guard), dropped by a replay rule.
6. A second guard of one unproven index, pruned.

## Plan: pruning a flag test that ends a pass

`if !(a && b) { break; }` leaves the flag's test as the branch that ends
the pass (`Branch(t, Leave, …Again)`). Pruning it to one arm is right only
where the bit at the pass's end is the one known at the branch, and every
interface now states turns at all valuations. In order, each a round:

1. **Turns at a run's end.** Weaken `SamePass.turn` and `EndsAlike.same`
   (`bytes_level_agree.hthr`) from every valuation to the end of a run:
   for `old.run(blocks, calls, fuel, c) = Done(e)`, `new.turn(e.words) =
   old.turn(e.words)`. `loop_pass_agrees` and `loop_alike` already hold
   each pass's start and end, so they pass the run along. The every-valuation
   proofs (`fuse_guards`, `sink_flag_tests`, branchless, `Body::unchanged`)
   give the new form by instantiation, and `Body::Sim`'s loop case
   (`merged_with_sim`) follows.
2. **A word kept to the end.** A lemma that a region whose instructions
   never write `id` (`instrs_write`, `bytes_level_from_function_ir_mem`)
   runs to an end with `id`'s word unchanged, so a bit read at a branch is
   the bit at the pass's end when the taken arm does not write it.
3. **The prune.** Either replay's pruned case (`Body::SimK`: drop
   `has_turns() = False` for an arm that keeps `condition`, `simk_turn`
   taking the run's end) or a loop pass after `sink_flag_tests` that uses
   `Known::through` and `Known::decision` on each arm's leaves
   (`bytes_level_search`). The pass is smaller: replay's planner
   (`Body::planned`) and its staged certificate stay as they are.
4. **Measure** on `ident_len`, `word_len`, `fast_scan`, and the regex
   scanners once branch claude/epic-darwin-1k89i2's break lands.

## Log

- 2026-12-18: Mapped the 7 items on master fc19428 (table above). Prototyped direct branching on `&&`/`||` in reflection when the twice-reflected arm is a bare `break`/next pass: `ident_len` 75 to 47 bytes (15 to 10 instructions per byte), `word_len` 64 to 42 (15 to 9), `fast_scan` 180 to 157, all certificates checked. Reverted: `scripts/linked --owned` refused 37 kernels' source pins (ring, slot map, robin hood and its poly rows, indexed heap, lexer escape, cc_solve), whose traces and pin generators spell a compound test as one branch on its flag. Design for the bytes-level route and the other items is in perf-and-optimizer-next-areas.md §3.1.
- 2026-12-18: Parent session's ident_run (matchers.hthr) reproduced on fc19428: the owned path does narrow a table-indexing byte after movzx, jumps over each inline table on every read, and masks an index under its own guard. Added as Next 1 and 5.
- 2026-12-18: Landed the loop pass `sink_flag_tests` (bytes_level_sink.hthr, registered in owned_plans): a flag's test moves into the flag join's arms, replay prunes it. `count_lower` (`if a <= b && b <= z { n += 1 }`) 84 to 56 bytes, 16 to 11 instructions per matching byte, certificate checked. Gated to a branch on a comparison of a constant-only flag: the first gate also moved static_btree's guarded reads and ran its certificate out of kernel fuel. No checked-in linked kernel changes (scripts/linked --owned: every row certified, uf_* at 12 GiB since their test module needs more than 8 GiB cold, on master as well). A test that ends a pass (`if !(a && b) { break; }`) is not pruned: replay relates turns at every valuation (see perf-and-optimizer-next-areas §3.1). Table placement needs a new Asm item through lib/std/arch and the Rust mirrors; assessed there.
- 2026-12-18: Still open: the flag test that ends a pass (plan above, several rounds), table placement ([[owned-table-after-routine]]), constant-left compares, the empty-else jump, identity narrowing and masks, and the twice-tested guard.
- 2026-12-24: Closed: merged into [[machine-code-speed-tools]]. The loop that it measured is the first routine such a script should compare
