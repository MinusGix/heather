---
title: heather build computes a larger table, or something prints it
status: closed
labels: [native,compiler]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-25
---

A table that the compiler computes itself works for small functions, as `crc_table` in the race. It stops when the function is larger:

```heather
fn nexts → List<u16> { cat_alone.table.next }                                       // examples/compiler-sketch/search.hthr

fn next_at(i: u64, there: i.toNat() < len(nexts)) → u16 { nexts[i] }
```

```
cannot compile next_at: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
```

The file checks, and so does `theorem right: Table(class := …, next := …, width := 16) = cat_alone.table { Refl() }` with the numbers written out, in a few seconds. So the checker computes the table without trouble, and only the way of `heather build` to its numbers has too few steps.

The way around is to have the numbers in the source and `Refl()` for whose they are. A script has to print them, since `heather run` only calls functions on machine words.

Two things would help: `heather build` computes such a list as the checker does for `Refl()`, or a command prints what a term computes to.

## Log

- 2026-12-25: Mended on claude/more-instructions (6656f5787, 45679fbbd). The steps weren't needed for the table: `read` counted its length one `Succ` at a time, and compared two loops that were known to agree. Now the kernel counts, and `count_lines(class(), next(), …)` for a pattern of four words (15 columns, 23 states) takes 4.4 of 10 million steps, for `[0-9]+\.[0-9]+` far fewer. A table several times as large would meet the limit again, which is the same as for proofs. bench/programs/grep_count is such a program.
