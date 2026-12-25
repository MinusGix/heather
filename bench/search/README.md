# A race for searching

How far is Heather from `rg`? [The grep in Heather](../../issues/grep-in-heather.md) is to take at most twice as long. Its searches are there and proved, and the program around them can't be compiled yet.
So here they search inside of a small frame in C, beside `rg` and GNU `grep`, for the same lines of the same texts.

- [The last run](results.md)
- [What would help most](../what-would-help.md#searching-beside-ripgrep), in order

```bash
scripts/search-race
```

It takes about five minutes. The first time it builds `rg` from crates.io, and needs the network for that. Nothing else should run meanwhile. `scripts/search-race --check` only looks whether all programs print the same.

## What is compared

**The question** is always `rg WORD FILE > out`, with one thread. All programs have to print the same bytes, or the race stops.

| Program | What it is |
| --- | --- |
| rg | ripgrep as it is built from source, with `-j1` |
| grep | GNU grep from the system, for bytes (`LC_ALL=C`) |
| ours | [frame.c](frame.c) reads 256 KB at a time and prints. What searches is Heather's: [`find_word`](../programs/find_word/find_word.hthr) for the word, [`find_in_lanes`](../programs/find_in_lanes/find_in_lanes.hthr) for the end of the line, `line_start` of [the library](../../lib/std/text/regex/search.hthr) for its start, and [`find_near`](../../lib/std/text/regex/near.hthr) for a pattern, by [two of its letters](../../docs/library/text-search-design.md#4-faster-than-the-table) |

**What is proved, and what isn't:** each of these functions finds what it says, down to its bytes. That the frame puts them together in the right way is not proved, only that it prints what `rg` prints here.

**The texts** are made from one commit of this repository, which [cases.toml](cases.toml) names. So they stay the same when the repository grows: `source` is all of its text files as one (78 MB), `english` its Markdown files (23 MB), and `log` eight times what `git log --numstat` says (12 MB).
They lie in memory (`/dev/shm`), so no disk takes part.

## Reading the results

- **Whole programs** are in milliseconds from the start of the program to its end, the middle of 15 rounds. From one run to the next they differ by 10 to 15%.
- **Only the search** is in cycles for a byte, for a text that is in memory already.
- **Where the time goes** is from samples, 20,000 in a second (`perf`, with the clock and not the processor's counters). "Reading" is copying from the system for us. `rg` maps the file into its memory instead, so for `rg` the time that a byte needs to arrive is a part of "finding the word".
- "A loop for its start" finds the same as the table alone (`table_from_is` in [parts.hthr](parts.hthr)). "Only around the dot" has no theorem, and is here to see what the next step is worth.

## Adding a question

An entry in [cases.toml](cases.toml), with a `word` or a `pattern`. There is no parser for patterns here, so a new pattern needs its automaton in `automata` of [frame.c](frame.c): a function from a state and a byte to the next state, in a line or two. It also needs a function in [near.hthr](near.hthr), where the pattern stands as one writes it, and its name in `scripts/search-race`.
