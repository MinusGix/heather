# A model of the processor

How many cycles does this code take, and which instruction is it that everything waits for? The processor doesn't say why. So here is a program that does what a processor does, in slow motion, and that can be asked.

- [How far it is off](results.md), for each program of [the race](../README.md) and for 60 short loops
- [The design](../../docs/native/processor-model-design.md): what it is for, and how the compiler and theorems are to use it

## Running it

```bash
scripts/race
```

```bash
scripts/clock --why quicksort
```

The race makes the programs and measures them, and `scripts/clock` runs each one an instruction at a time, writes down what every instruction did, and plays that back in the model. The first time takes about ten minutes for all programs, and later ones a minute.

| | |
| --- | --- |
| `scripts/clock` | each program in the model, next to the processor |
| `scripts/clock --why sum` | for each instruction of our version: how often it runs, how long it waits, and how often it is a wrong guess |
| `scripts/clock --versions heather --without 40251f,402522 quicksort` | what if the instructions at these two places did nothing? `--why` shows the places |
| `scripts/clock --small` | only the loop with the most rounds, in the [small model](../../lib/std/cost/processor.hthr) that Heather computes with |
| `scripts/clock --size 1` | with data for the second cache |
| `scripts/clock --measure` | the [short loops](../../profiles/loops.txt), on this processor and in the model |
| `scripts/clock --write` | everything, into [results.md](results.md) |

`scripts/clock --versions heather,choice` also takes machine code that `scripts/race --with choice=…` measured before.

## What it does

For each instruction, in order:

1. **It comes in**, up to 6 in a cycle, if there is room: at most 512 are on the way at a time, and 97 of them can wait for a unit (70 more for loads). A comparison and the jump after it count as one.
2. **It waits for what it reads**: registers, flags, and memory that a store before it wrote.
3. **It waits for a unit.** There are 5 for additions, 2 of them for shifts and jumps, one for multiplications, 3 for loads, 2 for stores.
4. **It takes its time.** A load asks three caches with their real sizes, and what lies in a row is fetched early.
5. **A jump is guessed** from the 34, 66 and 194 jumps before it. After a wrong guess nothing more comes in until the jump is done, and 14 cycles longer.

This is in [clock.rs](clock.rs), about 430 lines. `scripts/clock` says for each instruction what it reads, writes and needs. The numbers are in [golden_cove.toml](../../profiles/golden_cove.toml).

## Where the numbers are from

**Measured here**, on an Intel Xeon with Golden Cove cores (family 6, model 207), with the short loops: how long each instruction takes, how many run in a cycle, which ones go together as one, what a store costs that is loaded again, what a wrong guess costs, and how many jumps are remembered.

**Taken from elsewhere:** how many instructions are on the way and how many can wait (Intel's description of Golden Cove, and [LLVM's tables](../../profiles/llvm)), the 14 cycles after a wrong guess (LLVM), and that guesses look at the last 34, 66 and 194 jumps (["Half&Half"](https://halfandhalf.cpusec.org), 2023).
Measured, a wrong guess costs 20 or 21 cycles in all. The other 6 are jumps after it that the processor has to look up again.

**Fitted:** one number has no reason but that it fits best. A jump that was guessed right, but on a way that the processor hasn't seen lately, costs 2 cycles. "Lately" are the last 16 such ways.

A table is a start and no more. LLVM's says that an address with a scale, `[b + i*4]`, takes one cycle, and it takes two.

## Another processor

```bash
scripts/clock --here
```

This measures the processor that it runs on (`heather processor`, [how](../../profiles/README.md)), runs the race once, and compares the model with it: with the measured profile, with the one of a processor like it, and with the usual one. All of it is in one file at the end, `target/clock/here.txt`, and takes about half an hour.

`scripts/clock --processor FILE` takes any profile. If a loop differs (`--measure`), one number of the profile is wrong, since each loop is about one. Never correct a number for one program of the race.

## Where it is wrong

- **A jump that is never taken** costs nothing in the model. In quicksort, where the other jumps are hard to guess, it costs 0.9 cycles each time. [How that was found](../../docs/native/processor-model-design.md#a-second-example-why-quicksort-is-slower-than-gccs)
- `merge` is 1.2 to 1.5 times too slow in the model, for all three languages, and `utf8_valid` of ours 1.3 times. The jumps of both are nearly all learned by heart, and the model learns them less well than the processor.
- **Small inputs that the processor learns by heart**, in programs with many jumps. `json_scan` with its smallest text is 1.9 times too slow in the model, and 1.2 times with the next larger one. It is the same for gcc's code (2.1 and 1.2). `queens` was 1.5 and 1.1.
- **A long row of jumps.** Our `interpreter` had ten tests one after the other, and the model made it 1.5 times too slow for all sizes, since the fitted number above charges 2 cycles for each way that wasn't seen lately. Other values of that number, and longer memories (32 to 128 ways), were no better for all programs together. With the tests as a tree it is 1.2 times.
- **Where the code lies.** The same bytes, 16 bytes further on, can take up to 1.4 times as long (`interpreter`: 9.5 to 13.0 cycles). The race takes the middle of four places, and the model knows nothing of it.

## What it leaves out

- where instructions lie: the cache of decoded ones, a loop that starts in the middle of a line, code too large for its cache
- what was done after a wrong guess and thrown away, although its loads stay in the cache
- the limits on loads and stores on the way, but for the stores, and loads that ran before a store to the same place and have to be done again
- the table of pages (it matters for more than about 8 MB), and what fetches early in ways that aren't "the next line"
- another program on the same core, and a clock that changes
- vectors of 64 bytes, but for the few that the race has
