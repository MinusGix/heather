---
title: Tables of constants in machine code
status: open
labels: [native, x86, optimizer, perf, lost-in-cutover]
area: heather-in-heather
created: 2026-12-18
updated: 2026-12-24
milestone: [nc-way-down]
---

A checksum, a hash and a scanner look things up in tables of constants. The reader
accepts them. `crc32` in `lib/native/examples/crc32.hthr` computes its table in the source, and `by
read` makes code for it. **But no machine code comes out**: the last stage has no place for
the entries, and says only `ok = false`. `crc32` and `table` are two of the 12 examples (of 69) that don't compile.

```heather
fn power(i: u64, h: i.toNat() < 4) → u64 {
    let t: List<u64> = [1, 10, 100, 1000];
    t[i]
}
```

## What should happen

- The entries lie once in the program, after the code. Two functions with one table share it.
- Each entry has the size of its type. In the old toolchain a scanner of 2714 bytes had
  2048 bytes of table, because each class of a character took a whole word.
- The table is found relative to the instruction (`lea r, [rip + d]`), and the address is
  computed once, before the loop. The old code first put a table in the middle of the
  loop and jumped over it on each round.
- The proof is about the bytes, as for everything else. If the distance is wrong, the theorem doesn't check.
- The table can't be written.

## Done when

`crc32` compiles, `(compile_native(crc32::native)).ok = true` is a theorem in
`lib/native/examples/machine.hthr`, and its loop has one load from the table for each byte.

## What it assumes from elsewhere

- **[[elf64-structured-image]]** owns object files, where a table may get a section of its own.

The text before the move to K1: `git show legacy-final-2026-12:issues/owned-table-after-routine.md`.

## From merged issues

- [[rt-fixed-arrays-and-tables]]: The customers are SHA-256 (64 round constants) and scanners with a transition table.
