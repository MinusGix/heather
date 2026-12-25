---
title: A grep in Heather that can stand beside ripgrep
status: open
labels: [native, compiler, library, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-24
updated: 2026-12-25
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

**Measured beside `rg`** ([the race for searching](../bench/search/README.md), 2026-12-25). In a frame of C that reads and prints, `find_word` takes 0.6 to 1.1 times as long as `rg` on Heather's files, English text and a log. With the table for every byte, a pattern takes 1.1 to 6 times as long.
A word first and then the table takes 1.5 times for `\btheorem\b`. [What would help most](../bench/what-would-help.md#searching-beside-ripgrep) has the five next steps with what each is worth, and the first is steps 1 and 3 of section 4 in the design.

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

*From "files, terminal and clock", 2026-12-25.* **The source is there, with its theorem:** [examples/world/hgrep.hthr](../examples/world/hgrep.hthr), `hgrep WORD FILE...`, where a file may be a folder. `hgrep_promises` says what the statuses 0, 1 and 2 mean, for a run on Linux.

- **The search is a value,** [`LineSearch`](../lib/std/text/search.hthr), with the equation of [text-search-design.md](../docs/library/text-search-design.md): the lines of a text that fit are the next one that it finds, and those of the rest. It gets many lines at a time, so a fast one can jump. `LineSearch::word(word)` is the plain one, which tries every place.
- **The search with a table fits,** without a change to the program or its promise: [`SearchTable::search`](../lib/std/text/regex/line_search.hthr) makes a `LineSearch` of `find_line`, by `next_line`. `find_word` can come the same way, once it says where the line of the word begins and ends. For a compiled program it is one more equation in [native/text.hthr](../lib/native/text.hthr), for `next_with(word, text)`.
- **0, 1 or 2:** `main` says which, and a program says which status an error has (`failed` in `Program`).

**It is a program,** 14,732 bytes. `heather build examples/world/hgrep.hthr` makes and proves it from the source as it stands (`a_program_finds_the_lines_with_a_word` in `crates/k1-cli/tests/executables_with_files.rs`). It prints what `grep` prints for 3 MB of random lines. [How](../docs/language/outside-world-design.md#hgrep-as-a-program). Next:

- **The output has a page** ([how](output-with-a-page.md)): 127 calls of Linux for those 3 MB, and 6,396 before.
- **The fast search is in it:** `find_word`, with vector registers. Each routine of [native/lines.hthr](../lib/native/lines.hthr) is one proof: `find_word`, the line around a word, the plain search for a word that is empty or has a newline in it, the next piece of a file, and the loop.

`hgrep_promises` speaks of the text that the disk gives, and [`LineDisk::reads`](../lib/std/world/line_disk_right.hthr) says that this is what Linux sent, all of it and in order, or a beginning of it with a trouble.

**What's next, in this order** (2026-12-25, from "files, terminal and clock"):

1. **Which files aren't text, and `.gitignore`.** `hgrep` prints a line of a file with zeros in it as it is (`grep -a`), and `rg` leaves such files out. A first step is to look for a zero in the first piece of a file, and to say so in the promise. For `.gitignore` a program has to read a file and keep its patterns while it goes through folders.
2. [Programs with constants in their loops](constant-in-main-is-computed-by-the-kernel.md), since `main` of `hgrep` and `cat` is close to what one proof may take, and every option of `hgrep` adds to it.
3. More words at once, and a pattern from the command line.

## Done when

`hgrep` searches Heather's own repository with the patterns that people use, prints what `rg` prints, takes at most twice as long, and the theorem about the lines is for the bytes of the program.

## Log

- 2026-12-24: Step 2 for any automaton that reads a line: lib/std/text/regex/bytes.hthr checks a table of bytes against a Dfa, and lib/std/text/regex/search.hthr has the loop on words, find_line, with next_line: the lines from a place on that are wanted are the one it finds, and those after it. Still to come: a table in a program of the race, and the spelling of patterns.
- 2026-12-25: A table that is made from the pattern, with a theorem that it is right (`Dfa::table_is`), `r.grep(text)` with `grep_iff`, a loop that counts lines, and a program in the race, grep_count. The search for a word says where its line begins and ends (lib/std/text/word_lines.hthr), so it is a `LineSearch`, and hgrep uses it with the promise that it had. Next, in the order that the race beside rg measured: a word of the pattern first, only the letters around it, a loop for the start of the table.
- 2026-12-25: Patterns have `^`, `$` and `\b` now (`Pattern`, a type around `Regex`, question 164), and a pattern around a word is searched for with vector registers and two short walks (`Around`, `next_line_near`, `grep_word` in the race). For `\btheorem\b` the search alone takes less time than all of `rg`. The word is read off the pattern. Next: the spelling of patterns, and a loop for the start of the table.
- 2026-12-25: The output has a page, and a line can have 16 MiB. For each of the 6,861 text files in this repository, `hgrep theorem` prints what `grep -F theorem` prints. For 3 MB it asks Linux 50 times to read and 127 times to write.
- 2026-12-25: A whole program can search for a fixed pattern: `p.search(Refl())` is a LineSearch, and `copy_lines` with it compiles to 13 KB with its proof. The search alone is as fast as rg or faster for the three patterns of the race. The whole program isn't yet: it makes one call of Linux for each line that it prints, and reads 4 KB at a time. On 77 MB with 46,000 lines that fit it takes 60 ms for `\btheorem\b`. In the frame of the race, which reads 256 KB at a time and collects what it prints, the same search takes 30 on the 78 MB with all lines, as rg does ([[output-with-a-page]]). It also stops at a line of more than a page, so for this one the 86 long lines were left out ([[a-line-that-is-longer-than-the-page]]). Next: several words at once, a loop for the start of the table, and a table that is made when the program runs.
- 2026-12-25: The program can make the table for a pattern by itself, and `make_table_is` says that the table is right: lib/std/text/regex/row_table.hthr has the program (letters that the pattern can't tell apart, their numbers, a row for each state), row_rows.hthr the theorem. The compiler makes all twelve routines. Next: the parser on bytes, which writes the row.
- 2026-12-25: Any number of files, with their names in front of the lines, and `hgrep_promises` for all of them. The loop over files is in the library, [each_file.hthr](../lib/std/world/each_file.hthr), and `cat` uses it too. For the 6,885 text files of this repository, 81 MB in one call, the output is that of `grep -aFH`, byte by byte.
- 2026-12-25: **Whole folders.** `hgrep theorem lib docs issues crates` goes through 6,248 files and takes 50 ms, where `rg -j1` takes 55 and `grep -r` 50. The lines are the same for four words. The paths that wait are one vector of bytes ([paths.hthr](../lib/std/world/paths.hthr)), and `hgrep_promises` is about the files that the program finds on its way ([how](../docs/language/outside-world-design.md#folders-in-folders)). The program has 34 KB. A first build takes 3 minutes ([[a-program-with-a-vector-is-compiled-anew-for-each-try]]).
