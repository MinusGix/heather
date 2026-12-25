---
title: Where a word was found, the pattern is tried around it and not on the whole line
status: open
labels: [library, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

For `[0-9]+\.[0-9]+`, [the design](../docs/library/text-search-design.md#4-faster-than-the-table) searches for the dot with vector registers, and then walks the automaton over the line. A line of Heather's files has 52 bytes on average, and one of four has a dot in it, but these are the longer ones, with half of all bytes.
`rg` looks only at the letters around the dot. On the 78 MB of [the race](../bench/search/results.md):

| | Whole program | The search alone, cycles for a byte |
| --- | --: | --: |
| the table for every byte | 172 ms | 6.4 |
| the dot, then the table for its line | 122 | 4.9 |
| the dot, then the letter before and the one after | | **1.2** |
| `rg` | 53 | 1.8 (`regex`) |

For `\btheorem\b` it is the same: of 43 ms, the table takes 17, and `rg` needs 28 in all.

## What should happen

A pattern with a word that every match has in it is `before ++ word ++ after`. Where the word was found, two short walks are enough:

1. **forwards** from the end of the word, with an automaton for `after`
2. **backwards** from its start, with one for `before`, reversed

Both stop as soon as they know. For `[0-9]+`, that is after one letter.

The theorem: `(a ++ word ++ b).Within(line)` if and only if the word stands somewhere in the line with an end of a word of `a` before it and a beginning of a word of `b` behind it. `Regex` needs the reversed expression, with `r.reversed.Denotes(w) ↔ r.Denotes(w.reversed)`.

**Watch out:** if both walks fail, the word may stand in the line a second time. So the search goes on behind this place, and not behind the line.

## Done when

`[0-9]+\.[0-9]+` takes less than 70 ms in [the race](../bench/search/README.md), with the theorem of `next_line`.
