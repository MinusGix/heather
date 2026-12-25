# What processors take

A profile says what each thing costs on a processor: how many additions it does in a cycle, how long a load takes, what a wrong guess costs. [The model](../docs/native/processor-model-design.md) needs it to say which of two ways to write a loop is faster.
It never says which instructions there are.

| File | |
| --- | --- |
| [golden_cove.toml](golden_cove.toml) | Intel's Golden Cove, found by hand. It is the usual one, whatever one compiles on |
| [zen3.toml](zen3.toml) | AMD's Zen 3, from AMD's guide and a measurement on a Ryzen 5700X. Nobody has compared the model with programs there yet |
| [loops.txt](loops.txt) | about 60 loops that show one property each, as instructions and in bytes |
| [llvm](llvm) | seven processors from LLVM's tables, with a license of their own. Nothing reads them |

## Measuring one's own

```bash
heather processor
```

This runs the loops for four seconds and writes `processor.toml`. It needs no compiler, since Heather puts the program together from the bytes. A project that has this under `[build]` in its `heather.toml` is compiled by it:

```toml
processor = "processor.toml"
```

`heather build --processor zen3` does the same once. Without either it is `golden_cove`, the same on every computer, and the report says which it was. **No choice of the compiler rests on it yet:** [the first ones](../issues/optimizer-infers-from-a-processor-model.md) are still to come.

**It finds a processor that it doesn't know.** On an Intel Xeon with Golden Cove, begun as `zen3`, it changed 4 additions in a cycle to 5, 4 cycles for a load to 5, 1 cycle for `popcnt` to 3, and so on. In the end all numbers of `Speeds` were those that had been found by hand, but for a wrong guess (18 cycles and 20). It did so three times out of three.

**How good such a profile is,** on that Xeon, with the 40 programs of [the race](../bench/README.md) in three languages and the exact model (`scripts/clock`):

| Profile | Off by, in the middle | Less than a tenth off | Two versions of a program in the right order |
| --- | --: | --: | --: |
| by hand | 1.10 times | 78 of 120 | 62 of 64 |
| measured, begun as `golden_cove` | 1.11 | 78 | 62 of 64 |
| measured, begun as `zen3` | 1.12 | 73 | 62 of 64 |
| `zen3` as it is, the wrong processor | 1.14 | 67 | 61 of 64 |

**So the profile matters less than one would think.** Most of a program's time is in chains of operations and in wrong guesses, and there the two processors are alike. A profile makes a difference where a program uses what differs: `copy_bytes` one byte at a time is 0.67 cycles with the right one and 1.00 with the wrong one, gcc's `levenshtein` 6.5 and 4.5, and Rust's `count_bits` 2.0 and 1.5.

**How it measures.** The clock of a processor changes all the time, so a loop is compared with a chain of additions right before it, and an addition takes a cycle on all of them. Other programs only make a loop slower. So there are 20 short passes over a few seconds, and one of the fastest runs counts.
If the runs differ too much, it says so.

**What it doesn't measure** stays as in the profile that it began with: how many instructions are on the way at a time, how jumps are remembered, what is fetched early. `off`, how far off the model is, can only be known by comparing it with real programs:

```bash
scripts/clock --here
```

That takes about half an hour (26 minutes on four cores), runs [the race](../bench/README.md) once, and writes everything into `target/clock/here.txt`. It needs `gcc`, `rustc` and `python3`, and changes nothing in the repository.

## Adding one

A new profile is a file here, a line in `KNOWN` of [profile.rs](../crates/k1-cli/src/processor/profile.rs), and `Speeds` in [processor.hthr](../lib/std/cost/processor.hthr). A test compares the two.
