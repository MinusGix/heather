---
title: Read, write and copy bytes a word at a time
status: open
labels: [native, x86, memory, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer, nc-way-down]
created: 2026-11-25
updated: 2026-12-24
---

A buffer of bytes should be read and written a word at a time where the program treats it as words:

```
fn word_at(xs: List<u8>, i: u64, h: i.toNat() + 3 < len(xs)) → u32 {
    (xs[i].resize(32) << 24) | (xs[i + 1].resize(32) << 16) | (xs[i + 2].resize(32) << 8) | xs[i + 3].resize(32)
}
fn word_at::native → Native(word_at) { by read }
```

This is read today and becomes four loads, three shifts and three `or`s. It should be one load and a `bswap`. SHA-256 does this 16 times for
each block. The compiler has loads of 1, 2, 4 and 8 bytes, but only from a list whose elements have that size: `load` on a list of
bytes is a byte.

## What should happen

- **An operation** that reads 2, 4 or 8 bytes from a buffer of bytes, and one that writes them. The meaning is
  the library's (`lib/std/data/bitvec/bytes.hthr`), little-endian. The other order is a byte swap after it
  ([[x86-narrow-and-rotate-forms]]).
- **A rule** that joins byte loads next to each other into one, and stores in the same way. It must see through `i + 3` and `(i + 2) + 1`.
- **Copying a range.** `memcpy` in `lib/native/examples` moves one byte in each round, 0.64 ticks for a byte against gcc's 0.43. Words first and
  the last bytes one by one is several times better, for any length.
- **Areas that overlap.** The meaning of a copy is that all bytes are read first. A copy forwards by words is
  right only when the areas are apart, or the target lies before the source. Otherwise it goes backwards.
- **Filling** a range with one byte is the same loop with a constant.

## Done when

`word_at` has one load, `memcpy` moves eight bytes in each round, and a copy inside one buffer that overlaps is right in both directions.

## Worth reusing

`git show legacy-final-2026-12:lib/native/bytes_level/bytes_level_copy_run.hthr` (copies that may overlap) and `bytes_level_fill.hthr`,
`bytes_level_copy_pair.hthr` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/bytes-level-copy-and-halfwords.md`.
