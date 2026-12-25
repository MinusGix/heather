# A race against C and Rust

How fast is the code from Heather's compiler, and what makes the difference? The same programs are written in Heather, C and Rust, and each
asks a compiler one question. `scripts/race` compiles them, checks that all versions give the same answers, and measures them.

- [The last full run](results/README.md): a table, and a page for each program with its source, our machine code next to gcc's, and the reason for the difference
- [What would help most](what-would-help.md): the changes to the compiler, in order
- [A model of the processor](clock/README.md), which says why a program is as fast as it is, and [how far it is off](clock/results.md)
- [A race for searching](search/README.md), beside `rg` and GNU `grep`
- [Each full run](results/history.md) since the first, with the programs whose machine code got shorter, or longer (in bold)

## Running it

```bash
scripts/race
```

This takes about 15 minutes, since each program is timed at four places in memory. It takes two more after a change of the compiler or the library, and up to eight in a clean checkout, where it builds `heather` and checks the compiler's proofs first. It needs `gcc`, `rustc` and `python3`, on Linux and x86-64.

| | |
| --- | --- |
| `scripts/race sum crc32` | only these programs, and only printed |
| `scripts/race --check` | does every program compile, in a form no worse than in the last full run, and are the answers those of C? `scripts/test` runs this |
| `scripts/race --with branch=bench/what-if/branch` | also machine code that somebody wrote by hand, or that another version of the compiler made |
| `scripts/race --report` | what the optimizer says of each program: operations in a round, what saved most, what is left |
| `scripts/race --gains` | what each rule of the optimizer promises, and what it brings, with the rule off and on. Written to [gains.md](results/gains.md), in about half an hour |
| `scripts/race --rounds 9 --ms 100 sum` | more patience |

Some programs have a `time.hthr` beside them, with a theorem about how long they take at most, or how often they look at a byte: [find_byte](programs/find_byte/time.hthr), [automaton](programs/automaton/time.hthr), [count_words](programs/count_words/time.hthr). `scripts/test` checks them, and the race doesn't need them.

It uses the compiler in [lib/native](../lib/native) and nothing else. C is here only to compare with.

## Reading the results

The numbers are **cycles for one item**: a word, a byte, or a search. The table says which. Each program has up to three sizes: data that fits in the first cache,
in the second, and in neither.

| Column | What it shows |
| --- | --- |
| Heather | our compiler, with the first form of the program that it accepts |
| gcc -O2 | a good compiler without tricks. This is what we compare with |
| gcc -O3 -march=native | the same with vectors and all that this processor has. This is the second mark. The distance to `-O2` is what vectors would bring |
| rustc -O | Rust as one writes it, with its tests of places |

On a page, the number in front of an instruction says how often it runs for one item. **These counts are exact, and the times aren't.** The machine is shared, so a difference below
about 10% means nothing.

## How it measures

- **Answers first.** Every version runs at 47 sizes from 0 to 118 and at two large ones. Its buffers end where unreadable memory starts, so a read past the end stops the program.
  All answers have to be those of `gcc -O2`.
- **Instructions** are counted by stopping the processor after each one. This works on machines that hide their counters, as most cloud machines do.
- **Cycles** are time stamp ticks, divided by the ticks of a chain of additions that takes one cycle for each. It runs before and after, so a change of the clock doesn't matter.
- **Turns.** All versions take a turn, then all take another, three times, and the best round counts.
- **Four places.** The same code can take 1.4 times as long when it starts 16 bytes later, and [nobody knows why yet](../issues/native-loop-placement.md). So each version runs with its start at 0, 16, 32 and
  48 bytes after a multiple of 64. The tables have the middle of the four, and in brackets the best and the worst place. If two versions' brackets overlap, neither is faster for certain.
- **One function in each file.** Otherwise its place would depend on what was compiled before it.
- **All that a call runs** counts: the test at its start, if the function has one, and the routines that it calls. On a page, "a call starts here" marks where C enters.

Two things that misled us before: a compiler can drop work whose result nobody uses, so every answer is used. And a short input that comes again
and again teaches the processor its jumps. `lower_bound`, `hash_probe` and `parse_decimal` go through many different inputs for this reason. `utf8_valid` with 16 KB is learned by heart, so
its larger sizes say more.

## Adding a program

1. Make a folder in `programs/` with `NAME.hthr`, `NAME.c` and `NAME.rs`: the same algorithm in each, as one would like to write it, and not tuned by hand. A theorem is welcome if it is short.
2. Write its `case.c`: the inputs, the call, and the answer. [`race.h`](race.h) says what it has to define, and `sum` is a short example.
3. Give it an entry in [`programs.toml`](programs.toml). If the compiler refuses the form that you like, keep that first and add one that it accepts.
4. Run it, look at its page, and write `why`, with the number of `instructions` that the page ends with. When that number has changed since, the page says so.

## Trying a change before the compiler has it

`what-if/` has machine code that was written by hand, one folder for each change. It starts from the code in `what-if/reader`, which is the compiler's own, from the branch that reads each loop
once. `--with` races it, and checks its answers like all others. When the compiler makes such code itself, its folder can go.
