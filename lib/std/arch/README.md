# x86-64 in the K1 standard library

Use `--root lib` for both entry points. Run these commands from the repository root.

```sh
cargo build --release --bin heather
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-kp-cache --json lib/std/arch/x86_64/entry.hthr
target/release/heather check --root lib --deny-axioms --cache /tmp/k1-kp-cache --json lib/std/os/linux/entry.hthr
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

## Limits of the port

This is a partial migration from `legacy-final-2026-12`. The inventory below
counts checked source declarations, including theorems. Both entry files
contain only imports. CLI totals also include transitive dependencies.

* General decoder completeness and uniqueness, some control and foreign
  forms, undefined-flag reasoning, and the full fetch and shortening proofs
  remain open. The walker traverses typed instructions and does not implement
  the archived tactic.
* Copy and frame results cover snapshots and preservation under explicit
  step hypotheses. The complete heap injection, loan, stack arithmetic,
  call tracking and end-to-end SysV execution proofs remain open.
* The architecture uses `X86FetchAccess`, `X86InstructionBytes` and
  `advance_rip` with the machine library's increment operation. The existing
  `elf64_load` module exhausts cached-check fuel in `static_elf64_fetch_more`
  on the cutover baseline. The entries omit that module. Equivalence of
  the two fetch interfaces remains open.
* Linux still needs the full image residency, buffer soundness, stack probing
  execution and assembly-specific WP proofs. Trace determinism requires
  the local `Meets` hypotheses. The converse simulation and all archived
  syscall and entry argument results have not been recovered.

## Source inventory

### `lib/std/arch/x86_64/`

| File | Declarations | Theorems |
| --- | ---: | ---: |
| `x86_64.hthr` | 343 | 34 |
| `x86_64_asm.hthr` | 25 | 2 |
| `x86_64_asm_runs.hthr` | 15 | 1 |
| `x86_64_asm_table.hthr` | 9 | 2 |
| `x86_64_block.hthr` | 38 | 7 |
| `x86_64_byte_memory.hthr` | 21 | 11 |
| `x86_64_call_contract.hthr` | 18 | 4 |
| `x86_64_copy_append.hthr` | 1 | 1 |
| `x86_64_copy_contract.hthr` | 6 | 1 |
| `x86_64_copy_pair.hthr` | 9 | 1 |
| `x86_64_copy_readable.hthr` | 7 | 4 |
| `x86_64_copy_word.hthr` | 7 | 3 |
| `x86_64_data_read.hthr` | 79 | 18 |
| `x86_64_fetch.hthr` | 9 | 2 |
| `x86_64_fetched_code.hthr` | 9 | 2 |
| `x86_64_frame.hthr` | 3 | 2 |
| `x86_64_kept.hthr` | 20 | 10 |
| `x86_64_layout.hthr` | 15 | 2 |
| `x86_64_loop_runs.hthr` | 6 | 3 |
| `x86_64_memory_contract.hthr` | 74 | 17 |
| `x86_64_memory_operand.hthr` | 59 | 12 |
| `x86_64_memory_tiers.hthr` | 14 | 9 |
| `x86_64_relative_bounds.hthr` | 4 | 3 |
| `x86_64_relative_fit.hthr` | 4 | 3 |
| `x86_64_shorten.hthr` | 11 | 6 |
| `x86_64_shorten_lands.hthr` | 5 | 3 |
| `x86_64_stack.hthr` | 46 | 8 |
| `x86_64_stack_runs.hthr` | 9 | 3 |
| `x86_64_step_forms.hthr` | 118 | 15 |
| `x86_64_store.hthr` | 44 | 4 |
| `x86_64_sysv.hthr` | 36 | 21 |
| `x86_64_sysv_frame.hthr` | 9 | 3 |
| `x86_64_sysv_guard.hthr` | 7 | 2 |
| `x86_64_sysv_indirect.hthr` | 10 | 3 |
| `x86_64_sysv_scatter.hthr` | 17 | 3 |
| `x86_64_sysv_sret.hthr` | 13 | 3 |
| `x86_64_sysv_wide.hthr` | 11 | 2 |
| `x86_64_walk.hthr` | 7 | 3 |
| **Total** | **1138** | **233** |

### `lib/std/os/linux/`

| File | Declarations | Theorems |
| --- | ---: | ---: |
| `linux_x86_64_byte_memory.hthr` | 11 | 3 |
| `linux_x86_64_determinism.hthr` | 14 | 8 |
| `linux_x86_64_entry.hthr` | 13 | 7 |
| `linux_x86_64_image.hthr` | 37 | 12 |
| `linux_x86_64_io.hthr` | 46 | 8 |
| `linux_x86_64_sim.hthr` | 24 | 19 |
| `linux_x86_64_sim_co.hthr` | 7 | 6 |
| `linux_x86_64_sim_paid.hthr` | 12 | 10 |
| `linux_x86_64_stack_growth.hthr` | 32 | 15 |
| `linux_x86_64_wp.hthr` | 13 | 7 |
| **Total** | **209** | **95** |
