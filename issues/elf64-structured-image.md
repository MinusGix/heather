---
title: "Object files: several routines, tables, and declarations for Rust"
status: open
labels: [compiler, elf, lost-in-cutover]
area: heather-in-heather
created: 2026-09-07
updated: 2026-12-24
milestone: [nc-way-down]
---

`heather build main.hthr --export sum --obj sum.o --header sum.h` writes an object file that C can link, with a proof about the
exact file (`lib/native/object`, `crates/k1-cli/src/build/native.rs`, since 2026-12-24). It works for one function on words, `Bool` and buffers.
Two ordinary things are still refused:

```heather
fn fib(n: u64) → u64 decreases n.toNat() { if h: 1 < n { fib(n - 1) + fib(n - 2) } else { n } }
```

    cannot compile fib: it calls another function, or itself

and a function that looks something up in a table, such as CRC-32, since a file has only code.

## What is missing

- **Several routines in one file**, once calls are on `master`. Functions that share callees have the shared code once, also when
  neither calls the other. Two symbols with one name, a missing symbol or a jump that is too far are refused with a message.
- **How much stack it needs** is written beside each function. It comes from the depth of the calls and not from the function's place in
  the file.
- **Tables** in a section of their own, which can't be written or run ([[owned-table-after-routine]]).
- **Declarations for Rust**, as the header is for C. The previous toolchain wrote them.

The overview and roadmap for the ELF64 formalization is [docs/native/elf-design.md](../docs/native/elf-design.md). The handoff is [work/native-object-files.md](../work/native-object-files.md), and the way through C goes away with [[no-c-in-the-build]]. A
file that Linux runs by itself is [[static-linux-programs]].

## Done when

A C program and a Rust program call `crc32` and a function that calls another from such a file.

## Worth reusing

- `git show legacy-final-2026-12:docs/native/native-library-exports-design.md`: the contract, and
  why several entries are labels in one program.
- `git show legacy-final-2026-12:crates/cli/src/linked.rs`: it writes the Rust declarations, and a
  safe wrapper whose comment lists the theorem's assumptions.

The text before the move to K1: `git show legacy-final-2026-12:issues/elf64-structured-image.md`.

## From merged issues

- [[elf64-typed-flags]]: Unknown bits are refused when writing. A reader, if there is one, keeps them.
- [[x86-symbolic-fragment-layout]]: Data such as tables of constants is placed by the same step as code, with its own alignment, and a function reaches it by an address relative to the instruction.
- [[linked-program-entries-limits]]: Three cases that the old one refused: two exported functions that share callees but don't call each other, an exported function inside another's program that takes a buffer, and one inside a program that writes to memory. SHA-256 needed the second: init, update and finish are three entries, and the compression was in the file three times.
- [[native-library-exports-design]]: The Rust declarations are generated from the theorem, with safe wrappers that take `&[u8]` and `&mut [u8]`. For each condition of the theorem there is a test that breaks it and is refused: a buffer that is too short, two buffers that overlap, a buffer in the stack below the caller. The code runs at any address. Minus's order (2026-11-11): one compiler first, then export.
