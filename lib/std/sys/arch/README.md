# x86-64 in the K1 standard library

Use `--root lib` for both entry points. Run these commands from the repository root.

```sh
cargo build --release -p heather-k1-cli
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-kt-cache --json lib/std/sys/arch/x86_64.hthr
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-kt-cache --json lib/std/sys/os/linux.hthr
cargo test -p heather-k1-corpus --test std_arch_os
```

## Where to start

* `x86_64.hthr` defines registers, flags, instruction forms, encoding and execution.
  `x86_64_step_forms.hthr` contains the procedural decoder, byte certificates and
  a register-direct reference search. A successful certificate records which
  canonical or alternate encoding matched the entire input.
* `x86_64_byte_memory.hthr` uses the shared machine memory and permissions.
  `x86_64_memory_operand.hthr` handles effective addresses and memory instructions.
  `x86_64_fetched_code.hthr` and `x86_64_stack.hthr` connect fetched instructions,
  stores and stack operations to machine runs.
* `x86_64_asm.hthr` and `x86_64_asm_runs.hthr` describe assembly programs,
  label placement and execution at a site. The SysV modules encode private
  and public calling-convention adapters.
* Linux uses the shared ELF header, syscall events, worlds and interaction trees.
  `linux_x86_64_image.hthr` adds a writable segment and a note to the static ELF
  header. Use `io_base()` and `io_data_base()` for the file and data mappings.
  The loader takes an explicit non-wrapping offset condition. `image_offsets`
  derives that condition from a bound on the segment end.
* `linux_x86_64_sim_co.hthr` interprets native `CoITree` through the standard
  `CoTree` package. Silent steps after a finite prefix require machine progress.
  `linux_x86_64_wp.hthr` proves a backwards rule over fetched Linux steps.

## Proof coverage and remaining gaps

The comparison target is `legacy-final-2026-12`. The following results
describe the checked K1 interfaces.

* `decode_rr_complete` recovers the register operands for a classified opcode.
  Both ADD directions have unconditional proofs. `fetched_result` recovers the
  exact certified span, and equal lengths give step-form uniqueness.
  `cc_holds_fill` covers all condition codes when their input flags are defined.
  `x86_64_read_laws.hthr` proves agreement after erasing undefined flags for
  scalar loads, indexed byte loads and all three byte memory forms.
  General decoder completeness, prefix decoding with trailing bytes, the remaining
  indexed word and comparison laws, and instruction-wide flag proofs remain open.
* `relative_fits` handles arbitrary signed widths. `short_rel_fits` covers
  displacements from −128 through +127 using `seven_bit_factor()` at width 8. `Prog::selected_gaps` bounds both
  directions for a branch shortened to two bytes. `short_gap_lands` and
  `relative_gap_lands` give local landing rules. Whole-program safety still
  needs the assembly item cases, label and layout invariants, and a proof
  that the selection policy establishes each branch's bounds.
* `Injected::kept` transports the heap, references and arena under byte
  agreement. `Loan::injected_through` preserves injection through stack-only
  stores. Copy proofs cover plain readable spans and word-store addresses.
  Heap mutation, pointer relocation and full pair execution remain open.
* `stack_pop_push` proves stack address cancellation. `stack_form_step`
  connects fetched stack forms to machine steps. Frame proofs compose RIP
  advances and normalization states. Guard, sret and wide proofs cover
  register blocks including the sixth argument reload. Full fetched adapter
  runs, call tracking, frame storage and scatter proofs remain open.
* `X86Memory::loaded_resident` uses an explicit `ImageWindow`. Deriving that
  window from ELF bounds remains open. The byte view and stack-growth proofs
  use permission and separation hypotheses. Full word and store soundness
  and execution of the generated probes remain open. Both entries still
  omit `elf64_load`. Equivalence of the shared and x86 fetch interfaces
  remains open.
* `wp_site` and `wp_called` consume site reachability and a register contract
  run respectively. The caller must still establish those runs. Buffer and
  NUL-terminated path uniqueness, a concrete resumption for an answered call,
  and `sim_every_run` extend the I/O results. Trace equality still requires
  local `Meets`, related states and agreeing answers. Full concrete trace
  conversion and the remaining syscall and entry argument proofs are open.

## Source inventory

Before means `origin/master` at `b89daf563`, including the KP port.
After means this KT branch. Counts follow `std_arch_os` and include each
theorem in the declaration total. Import-only entries count as files.
The CLI also counts transitive dependencies. The two directories together
grew from **1,347 declarations and 328 theorems** to **1,470 and 441**.

### `lib/std/arch/x86_64/`

| File | Declarations before | After | Theorems before | After |
| --- | ---: | ---: | ---: | ---: |
| `entry.hthr` | 0 | 0 | 0 | 0 |
| `x86_64.hthr` | 343 | 343 | 34 | 34 |
| `x86_64_asm.hthr` | 25 | 25 | 2 | 2 |
| `x86_64_asm_runs.hthr` | 15 | 15 | 1 | 1 |
| `x86_64_asm_table.hthr` | 9 | 9 | 2 | 2 |
| `x86_64_block.hthr` | 38 | 38 | 7 | 7 |
| `x86_64_byte_memory.hthr` | 21 | 21 | 11 | 11 |
| `x86_64_call_contract.hthr` | 18 | 18 | 4 | 4 |
| `x86_64_copy_append.hthr` | 1 | 1 | 1 | 1 |
| `x86_64_copy_contract.hthr` | 6 | 6 | 1 | 1 |
| `x86_64_copy_pair.hthr` | 9 | 9 | 1 | 1 |
| `x86_64_copy_readable.hthr` | 7 | 10 | 4 | 7 |
| `x86_64_copy_word.hthr` | 7 | 8 | 3 | 4 |
| `x86_64_data_read.hthr` | 79 | 79 | 18 | 18 |
| `x86_64_fetch.hthr` | 9 | 19 | 2 | 11 |
| `x86_64_fetched_code.hthr` | 9 | 9 | 2 | 2 |
| `x86_64_frame.hthr` | 3 | 3 | 2 | 2 |
| `x86_64_kept.hthr` | 20 | 20 | 10 | 10 |
| `x86_64_layout.hthr` | 15 | 16 | 2 | 2 |
| `x86_64_loop_runs.hthr` | 6 | 6 | 3 | 3 |
| `x86_64_memory_contract.hthr` | 74 | 81 | 17 | 22 |
| `x86_64_memory_operand.hthr` | 59 | 59 | 12 | 12 |
| `x86_64_memory_tiers.hthr` | 14 | 24 | 9 | 19 |
| `x86_64_read_laws.hthr` | 0 | 13 | 0 | 13 |
| `x86_64_relative_bounds.hthr` | 4 | 4 | 3 | 3 |
| `x86_64_relative_fit.hthr` | 4 | 11 | 3 | 11 |
| `x86_64_shorten.hthr` | 11 | 22 | 6 | 16 |
| `x86_64_shorten_lands.hthr` | 5 | 15 | 3 | 13 |
| `x86_64_stack.hthr` | 46 | 46 | 8 | 8 |
| `x86_64_stack_runs.hthr` | 9 | 13 | 3 | 7 |
| `x86_64_step_forms.hthr` | 118 | 126 | 15 | 21 |
| `x86_64_store.hthr` | 44 | 44 | 4 | 4 |
| `x86_64_sysv.hthr` | 36 | 36 | 21 | 21 |
| `x86_64_sysv_frame.hthr` | 9 | 13 | 3 | 7 |
| `x86_64_sysv_guard.hthr` | 7 | 10 | 2 | 4 |
| `x86_64_sysv_indirect.hthr` | 10 | 10 | 3 | 3 |
| `x86_64_sysv_scatter.hthr` | 17 | 17 | 3 | 3 |
| `x86_64_sysv_sret.hthr` | 13 | 16 | 3 | 5 |
| `x86_64_sysv_wide.hthr` | 11 | 15 | 2 | 5 |
| `x86_64_walk.hthr` | 7 | 7 | 3 | 3 |
| **Total** | 1138 | 1237 | 233 | 323 |

### `lib/std/os/linux/`

| File | Declarations before | After | Theorems before | After |
| --- | ---: | ---: | ---: | ---: |
| `entry.hthr` | 0 | 0 | 0 | 0 |
| `linux_x86_64_byte_memory.hthr` | 11 | 13 | 3 | 5 |
| `linux_x86_64_determinism.hthr` | 14 | 18 | 8 | 12 |
| `linux_x86_64_entry.hthr` | 13 | 13 | 7 | 7 |
| `linux_x86_64_image.hthr` | 37 | 46 | 12 | 20 |
| `linux_x86_64_io.hthr` | 46 | 46 | 8 | 8 |
| `linux_x86_64_sim.hthr` | 24 | 24 | 19 | 19 |
| `linux_x86_64_sim_co.hthr` | 7 | 7 | 6 | 6 |
| `linux_x86_64_sim_paid.hthr` | 12 | 12 | 10 | 10 |
| `linux_x86_64_stack_growth.hthr` | 32 | 34 | 15 | 17 |
| `linux_x86_64_wp.hthr` | 13 | 20 | 7 | 14 |
| **Total** | 209 | 233 | 95 | 118 |
