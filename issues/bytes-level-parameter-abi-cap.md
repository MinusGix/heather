---
title: Lift the 8-word parameter_registers() entry cap in bytes_level
status: closed
labels: [native,ownership,bytes-level,abi]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-09
updated: 2026-12-16
---

In `lib/native/function_ir/function_ir_lower_calls.hthr`, `parameter_registers()`
is fixed at 8 registers (`argument_registers() ++ [R10, R11]`, every caller-saved
GPR except `RAX`), and `bytes_level_routines.hthr` requires every routine's
parameters to fit in `parameter_registers()` (`Routine::loads_few`:
`r.loads() <= 2`, with `count <= 2` and `deep: 24 <= d` threaded through
`bytes_level_{routines,frame,lower}.hthr` and `function_ir_lower_calls.hthr`).

Because each `&mut List<u64>` uses 2 argument words (`ptr, len`) and lifted
`for`/`while` loops pass all captured locals + mutable state + loop index as
parameters, larger imperative kernels hit this 8-word cap quickly (e.g.,
`lib/native/solver/cutsat_native.hthr` had to recompute `stride = n_vars + 5`
inside 9 loops and bit-pack two 32+32 pairs to stay under 8 words).

## Architecture Notes

- Body-level frame spilling **already exists** (`bytes_level_frame.hthr`,
  `bytes_level_plan.hthr`: `Top::spill`, `spill_victim`, `slot_cap`).
- The 8-word ceiling is solely an entry-contract assumption (`input_file` only
  models incoming parameters in registers, loading at most 2 stack args into
  `R10`/`R11` in the prologue).
- Lifting it cleanly means allowing parameters past the 6 SysV argument
  registers (or past the 8 `parameter_registers()`) to enter in frame/caller
  stack slots, and updating the stack-room / call-step invariants across
  `bytes_level_{routines,frame,lower}.hthr` and `function_ir_lower_calls.hthr`.
- **Priority / timing:** Deliberately deferred until tactic automation (`hgrind`
  / `cutsat` / `wp`) reduces the mechanical proof churn in those four files, or
  mitigated earlier by passing read-only/context structs by `&T` (1 word).

## Related

- `lib/native/function_ir/function_ir_lower_calls.hthr` (`parameter_registers`)
- `lib/native/bytes_level/bytes_level_{routines,frame,lower,plan}.hthr`
- [[bytes-level-lowering]]

## Done when

- `bytes_level` routines and lifted loops accept >8 parameter words cleanly with
  zero-axiom `EndToEnd` certification, without manual bit-packing workarounds.

## Log

### 2026-12-15

The incoming argument lemmas in `lib/native/bytes_level/bytes_level_incoming.hthr`
now recover a caller word through an unchanged argument area, accounting for
the callee's frame and return address. `call_ninth` checks a concrete CALL,
load, RET and caller cleanup for arbitrary word values. It starts after
argument setup. The caller needs 32 bytes including the CALL push and
31 is refused.

`Routine::lower_incoming` now plans read-only incoming slots for a
frameless routine using `plan_top` and `emit_by`. The `setup_call_release`
proof in `bytes_level_incoming_plan_tests.hthr` starts before argument
setup and verifies the planned ninth-word projection through caller
cleanup. The nested test returns with 40 bytes and faults with 39.
Extend this to writable spill frames and call saves, then compose with
`Program::lower` before lifting the production limit.

The public System V adapter handles full-width words seven and eight in
place, plus a narrow seventh on its own private copy. The linked indexed
heap insertions use the eight-word case. See [[owned-soa-insert-staging]].
- 2026-12-15: Routine::lower_incoming can now reserve call saves and writable spill slots below RET. The nine-word test makes two calls, returns 90 at 56 bytes and faults at 55. reload_after_both proves the emitted reload under the prior-write bound. General lowering still needs to establish this bound across calls and lift the eight-word cap.
- 2026-12-15: Production planning and Program::lower now seed private incoming slots after the six registers. Incoming stack words and spills share 256 slots. EndToEnd checks wide_fold in examples/owned-native/stack_calls.hthr with a list, seven captured scalars and an accumulator. The optimized ELF returns 26 on [1,2,3,4] and 1 through 7. Internal nine- and 21-word calls, public narrow 23-word calls and 262/263 boundary checks cover the wider ABI. Some guarded or spilling layouts still require more room than the available frame.
- 2026-12-16: Checked the unused suffix rule at the public limit. Reading through argument 9 of 262 uses three private slots and 47 bytes of routine code, compared with 4,071 before. Reading argument 262 preserves all 256 slots. Both versions passed 2,048 C comparisons each. The incoming pressure tests also check 48 vs 47 bytes with a spill and a call save, and 160 vs 159 when forwarding 19 arguments.
- 2026-12-16: Private copies now follow live stack arguments. Returning word 9 or 262 of 262 uses one slot and 27 or 30 code bytes respectively. The spill and save case returns 50 with 48 bytes and faults at 47. Its placement proof charges 40 plus 24 bytes. Public bounds include the checked callee paths. Nine-word span readers and writers also pass the C caller with distinct last arguments and canaries.
