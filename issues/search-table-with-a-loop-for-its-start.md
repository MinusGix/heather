---
title: While nothing has begun, a table needs no load that waits for the one before
status: open
labels: [library, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

`find_line` in [search.hthr](../lib/std/text/regex/search.hthr) takes 6.2 cycles for a byte. Each step is a load that needs the one before, and the processor can't do two at once. But most of the time a pattern hasn't begun, and then the next row is the one that it is at already.
GNU `grep` uses this, and for `[A-Z][0-9][A-Z]` it is much faster than `rg` (103 ms and 154, for 78 MB).

One `if` in the same loop does it, and our compiler makes good code of it. `stays[b]` says that `b` leads from the first row back to it:

```heather
while i < n && row != 0 {
    if row != start || stays[xs[i]] == 0 {
        row := ByteTable::step(class, next, row, xs[i]);
    }
    i := i + 1;
}
```

The processor guesses the `if`, and while it is right, nothing waits. This is `table_from` in [parts.hthr](../bench/search/parts.hthr). In cycles for a byte, [measured](../bench/search/results.md):

| | `find_line` | with the `if` | `rg`'s `regex` |
| --- | --: | --: | --: |
| `[A-Z][0-9][A-Z]` | 6.2 | **3.6 to 4.3** | 6.4 |
| `[0-9]+\.[0-9]+` | 6.4 | **3.2 to 3.8** | 1.8 |
| `\btheorem\b` | 6.9 | **10.3** | 0.5 |

**So not always.** In `\btheorem\b` something begins at each word, the guess is wrong all the time, and it costs a half more. Whoever makes the table can count: in how many of 256 bytes does `stays` hold, or better, in how many of the first 4,096 bytes of the file.
A pattern with a word in it doesn't need this loop at all, but [the word first](search-looks-around-the-word-and-not-at-the-line.md).

**The theorem is there**, 40 lines, in the same file:

```heather
theorem table_from_is(…, back: ∀ b: u8, ∀ there: b.toNat() < len(stays), ¬(stays[b] = 0) → ByteTable::step(class, next, start, b) = start):
    table_from(stays, class, next, start, xs, n, from, fits, all) = find_line(class, next, start, xs, n, from, fits)
```

So `next_line` holds for the new loop after one rewrite.

## Done when

Both loops are in the library with this theorem. The search chooses one of them, and in [the race](../bench/search/README.md) no pattern gets slower.

## Log

- 2026-12-25: `[A-Z][0-9][A-Z]` doesn't need this loop any more: a search for two of its letters takes a sixth of the time. What needs it are patterns whose letters are all common, such as `\w+\s+\w+`, where the search for two letters stops at every fourth place. `p.plan().rate` says how common they are, among 100 million places, so the choice can be made when compiling. The same loop is the way out for a line where the two short walks go far again and again, which takes time with the square of its length now: after a number of letters, the table goes on for the whole line.
- 2026-12-25: The way out for long lines is there (`few_walks` and `line_has` in lib/std/text/regex/near.hthr): after 64 walks that failed, the table for whole lines says whether the line has a match. `x.*theorem` on one line of 512 KB takes 1.3 ms and took 31.7 seconds, and twice the length takes twice the time. The three patterns of the race are as fast as before. So what is left here is only the choice of the table for patterns whose letters are common.
