---
title: The emitted K0.5 ELF is not tied to the program its theorems describe
status: open
labels: [kernel,k0,native,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 2).

## Problem

The K0.5 theorems are about `k0_5_elf_prog()` and the bytes
`x86_64_asm::assemble(no_fills(), k0_5_elf_prog(), Nil)`. The file
`heather export-k0 --emit-k0-5` writes is produced another way
(`crates/cli/src/export_k0.rs`, `emit_k0_5_elf`):

1. a probe module written as a Rust string serializes the program to numbers
   (`k0_prog_nums`), read through the untrusted evaluator;
2. `assemble_prog_numbers`, a second x86-64 assembler written in Rust, turns
   the numbers into bytes;
3. the only check is `code.len() == prog_len(k0_5_elf_prog())`.

A jump to a label the Rust assembler did not record is encoded as a jump to
offset 0 (`unwrap_or(0)`), and displacements are narrowed with `as i32` /
`as i8`. No test runs the emission. Nothing compares its bytes with the
Heather assembler's.

`compile-owned` does this properly: its certificate has a `{p}_bytes` theorem
equating the program's bytes with the literal written to disk.

## Done when

- An unresolved label or a displacement that does not fit is an error.
- The emitted code bytes are compared, on every emission, with
  `assemble(no_fills(), k0_5_elf_prog(), Nil)` as Heather computes it.
- A test emits the ELF and runs it on a small accepted and a small rejected
  certificate.
- Stretch: a kernel-checked theorem equating the assembled bytes with a
  literal, as `compile-owned` has, so that the comparison does not rest on
  the untrusted evaluator.

## Log

- 2026-12-17: Done, apart from the stretch item.

  - `lib/std/arch/x86_64/x86_64_asm_linear.hthr`: `assemble_linear`, an
    assembler that resolves labels from one table built in a single pass, with
    `assemble_linear_is: assemble_linear(fills, p) = assemble(fills, p, Nil)`
    for every program. Checked with `--deny-axioms`.
  - `lib/c0/k0_5_elf_image.hthr`: `k0_5_elf_file()` (header, then
    `assemble(no_fills(), k0_5_elf_prog(), Nil)`), the runnable
    `k0_5_elf_file_linear()`, and `k0_5_elf_file_linear_is` equating them.
  - `emit_k0_5_elf` writes the numbers `k0_5_elf_file_nats()` evaluates to. The
    Rust assembler stays as a cross-check: every byte must match or nothing is
    written, and it now fails on an undefined label or a displacement that does
    not fit. The path to give is `lib/c0/k0_5_elf_image.hthr`.
  - The bytes did not change: SHA-256 d6fe7c20…573b, 198,628 bytes, before and
    after. `crates/cli/tests/k0_5_elf.rs` pins that and runs the executable on
    the conformance corpus.

  Still open: the evaluation of `k0_5_elf_file_nats()` to the literal bytes is
  done by the evaluator (`crates/run`), not the kernel. A kernel-checked
  `… = <literal>` theorem, as `compile-owned` has, would remove that. Tried
  once in one piece: `heather eval --check lib/c0/k0_5_elf_image.hthr
  "k0_5_elf_file_nats()"` reads the value in half a minute, and then the
  kernel runs out of conversion fuel deciding the `refl`. It would have to be
  staged, for example one theorem per routine of the program, joined by the
  append form of `code_from_is`. Two independent assemblers agreeing is the
  evidence until then.
