---
title: Write compiled code to an object file that C and Rust can link
status: open
labels: [compiler, elf, lost-in-cutover]
area: heather-in-heather
created: 2026-09-07
updated: 2026-12-24
milestone: [nc-way-down]
---

Someone who has compiled a Heather function wants a file that a C or Rust program can link:

```
fn sum(xs: List<u8>) → u64 { let mut total := 0; for x in xs { total := total + x.as_u64(); } total }
fn sum_native → Native(sum) { by read }
```

Today `Native::compile_native(sum_native)` gives the bytes, with a theorem about them, and that is
where it stops. Nothing writes them to a file. The previous toolchain wrote assembly for about a
hundred functions that were linked into its own program (`crates/linked/generated`), and whole ELF
files.

## What should happen

One command writes an object file with the bytes, a symbol for each exported function, and a C
header. `docs/native/compiler-design.md` §4 says what the theorem about an exported function is,
§12 the order of work.

- **The file's layout is data.** Headers, segments, sections and symbols are records with one
  encoder. `lib/std/sys/os/linux/elf64/core.hthr` has the ELF header as one literal list of bytes
  and refuses files over 65,535 bytes.
- **Flags have types.** Read, write and execute permissions, segment kinds and the header's machine
  flags are different types with explicit numbers. A segment that can be both written and executed
  is refused.
- **Several functions in one file.** Placement is deterministic. Two symbols with one name, a
  missing symbol, an overlap or a jump that is too far are refused with a message.
- **Functions that share callees** have the shared code once, also when neither calls the other.
- **What the caller has to give** is written beside each function: valid and separate areas of
  memory, their lengths, and how much stack. The stack comes from the depth of the calls and not
  from the function's place in the file.
- **The bytes in the file are the ones in the theorem.** The command checks this when it writes.

Relocations against other files and shared libraries can wait.

## Done when

A C program and a Rust program call `sum` from such a file, and `readelf` and `objdump` accept it.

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
- [[native-library-exports-design]]: - [[native-library-exports-design]]: The Rust declarations are generated from the theorem, with safe wrappers that take `&[u8]` and `&mut [u8]`. For each condition of the theorem there is a test that breaks it and is refused: a buffer that is too short, two buffers that overlap, a buffer in the stack below the caller. The code runs at any address. Minus's order (2026-11-11): one compiler first, then export.
