---
title: A file is read 4 KB at a time, and with 64 KB it takes a fifth less
status: open
labels: [library, native, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

[cat.hthr](../bench/search/cat.hthr) reads and prints 78 MB in 36 to 40 ms, and `cat` in 23 to 27. Each `read` and each `write` has 4,096 bytes, so there are 38,000 calls of the system, and `cat` takes 128 KB in each. The same with `dd`, where only the size differs:

| Bytes in a call | 4 KB | 64 KB | 128 KB | 256 KB |
| --- | --: | --: | --: | --: |
| reading and writing 78 MB, ms | 36 | 29 | 29 | 30 |

A search only reads, so it gains less: 22 ms with 4 KB and 18 with 64 KB ([the frame](../bench/search/frame.c) with `find_word`). More than 1 MB is slower again, since it doesn't fit into the second cache.

Our program starts faster than all others, by the way: 0.16 ms, where `cat` takes 1 and `rg` 2.

## Done when

`StandardDisk` and `Paged` can have 64 KB, and `cat.hthr` takes at most a tenth longer than `cat` in [the race](../bench/search/README.md).
