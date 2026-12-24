---
title: A grep in Heather that can stand beside ripgrep
status: open
labels: [native, compiler, library, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24: "Small grep would be good though I'd target more full ripgrep, we can get regex working efficiently, use it as a strong target for making things fast and elegant."

The first larger program. It needs nearly everything that is being built: arguments, files, errors as `Result`, memory that grows, tables, vector registers, and later directories and threads. And it has a program to be compared with, `rg`, with `rg -j1` until step 5.

## What is proved about it

[examples/compiler-sketch/grep.hthr](../examples/compiler-sketch/grep.hthr) has the slow and plain `grep(r, text)`, with both directions: what is printed is a line of the text with the pattern in it (`printed_has_it`), and no such line is left out (`nothing_is_missed`). The fast program prints the same lines as this one. Each step below only has to show that.

## What there is

| | |
| --- | --- |
| Patterns and what they mean | `lib/std/text/regex`: `Denotes`, derivatives, `Dfa`, a table that is checked against the pattern (`RegexTable::check`), the longest match, UTF-8. On lists of ℕ, and proved |
| A search for a word in vector registers | `bench/programs/find_word`: 0.16 cycles a byte where `memmem` takes 0.41, proved to give the first place where the word stands |
| A search for one byte in vector registers | `bench/programs/find_in_lanes`: 0.06 cycles a byte, proved to be the plain loop |
| The loop of an automaton | `bench/programs/automaton`: as fast as gcc's, about 7 cycles a byte. Its table comes from C, and no theorem says which pattern it is for |
| The compiler before K1 | had matchers with proofs, `lib/std/text/regex/matcher.hthr` and `native.hthr` in `legacy-final-2026-12`, with `docs/native/regex-benchmarks.md` against RE2 |

**Missing in patterns:** `.`, `^`, `$`, `\d`, `\w`, `\b`, `[^a]`, `{2,5}`, and `-i`. A `.` stands for itself today.

The design for patterns, steps 2 and 3, is [text-search-design.md](../docs/library/text-search-design.md), with the functions in [search.hthr](../examples/compiler-sketch/search.hthr).

## Steps

1. **A word in a file:** `hgrep WORD FILE`. The first byte (or the rarest) by vector registers, then a comparison. No memory that grows is needed. After `cat`.
2. **A pattern:** parsed when the program runs, made into a table of bytes, and walked. The table needs memory that grows. One theorem joins the walk on words to `Regex::Denotes`.
3. **Fast:** search for a word that every match has with vector registers, and start the automaton only there. Several words at once. Rows of the table are only made when they are reached, since a pattern can have very many.
4. **Many files:** directories, `.gitignore`, line numbers, colours, files that aren't text.
5. **Several threads,** a file for each. This waits for threads in the language.

What had to be written otherwise than one wanted, goes on a list as in [what-would-help.md](../bench/what-would-help.md), and the compiler gets better instead of the program worse.

## Step 1, the program around the search

*From "files, terminal and clock", 2026-12-24, before it is begun.* What [examples/world/grep.hthr](../examples/world/grep.hthr) proves is about any input and any output: `grep_tells` says that `out` was given the lines with the word, and what each answer means. So the compiled program needs no new claims, only things to read from and write to that code can have, and a proof for each that it is what the plain one is.

| | Plain | For code | |
| --- | --- | --- | --- |
| **output** | `Buffered` | `Paged`, a page and a count | `Paged::same` is proved |
| **file** | `Folder` | `StandardDisk` | compiles, one file at a time |
| **lines** | `Lines`, which joins the end of one piece with the beginning of the next | a page for the line. Bytes go into it until the newline | to do, with a theorem as `Paged::same` |
| **search** | `has(word, line)`, a `Bool` | passed in, with the proof that it gives the same `Bool` | the session for x86 instructions |

- **A line that doesn't fit into its page is an error,** `line too long`, with status 2. The theorem says so: `Ok` means that every line was looked at.
- **The search is a value and not a class.** A class is found by its type, and here one program has several searches for one kind of text (one byte, a word, later an automaton):

  ```heather
  struct Search {
      in_line: Text → Bool,
      is: ∀ line: Text, in_line(line) = has(word, line),
  }
  ```

- **It needs three pages,** for the file, the line and the output, and a program has one today (`Native::Room`). They could be blocks of the class `Memory` instead, once a program can lend that.
- **0, 1 or 2** is one `match` in `main`: something was printed, nothing was, or an `Err`.

## Done when

`hgrep` searches Heather's own repository with the patterns that people use, prints what `rg` prints, takes at most twice as long, and the theorem about the lines is for the bytes of the program.

## Log

- 2026-12-24: Step 2 for any automaton that reads a line: lib/std/text/regex/bytes.hthr checks a table of bytes against a Dfa, and lib/std/text/regex/search.hthr has the loop on words, find_line, with next_line: the lines from a place on that are wanted are the one it finds, and those after it. Still to come: a table in a program of the race, and the spelling of patterns.
