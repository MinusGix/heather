---
title: owned I/O: a function cannot allocate a buffer (Fresh is not placed)
status: open
labels: [ownership,io,native,allocation]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

An I/O `owned fn` takes its buffer from the caller: `heather
compile-owned … --arg zeros:4096` pre-allocates it in the ELF's prelude.
There is no way for the function to allocate one (`Stmt::Fresh` is
outside placement's fragment, `place_why` fault 8), so a program's memory
is fixed at build time, and a filter that needs a buffer sized by its
input (a line longer than the buffer, `sort`) cannot be written.

Wanted: `Fresh` placed against a bump allocator in the bytes level (or an
`mmap`/`brk` system call as a world statement), with the checker's
ownership of the fresh sequence carried to the lowering.

## Related
- [[owned-ergonomics-and-magick]]
