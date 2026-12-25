---
title: write_number asks Linux once for each digit
status: open
labels: [native,library,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

`write_number` in [tell.hthr](../lib/std/world/tell.hthr) writes each digit by itself, and an `Output` keeps nothing back. So a program that prints numbers with it asks Linux once for each byte.

Counted on 2026-12-25 with `strace -c` on [last_first.hthr](../lib/native/examples/last_first.hthr), which prints 20,000 numbers: 108,894 calls of `write` for 108,894 bytes, next to 28 of `read` and 5 of `mmap`. With two million numbers, the program takes 1.4 s, and more than half of that is time in Linux. `tac` takes 0.02 s for the same lines.

What would help, from small to large:

1. `write_number` puts its digits into a buffer of 20 bytes and writes that once.
2. An output that collects a page before it asks, as `Input` does for reading. Then what a program has written when it runs out of memory is still a beginning, but `AllOrOutOfMemory` has to say when the rest goes out.
