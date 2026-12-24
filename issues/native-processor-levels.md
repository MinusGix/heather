---
title: Compile for newer processors: levels, single features, and how a user chooses
status: open
labels: [k1,native,machine-code]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`compile` in [`lib/native/machine/compiled.hthr`](../lib/native/machine/compiled.hthr) takes a `Target`
([`target.hthr`](../lib/native/machine/target.hthr)). There is one, `x86_64`, and `Target::usual` names it as
the default. Minus decided this on 2026-12-23: the default is the common one, the same as Rust's.

**The command has to say it.** `Target::assumed(t)` is the line that a user has to see. `heather build` goes through
C today, so nothing prints it yet. When the command uses this compiler, it prints that line.

## The levels

They are defined in the [System V ABI for x86-64](https://gitlab.com/x86-psABIs/x86-64-ABI). Each has all that the ones before it have.

| Level | First processors | Adds |
| --- | --- | --- |
| `x86-64`, or v1 | 2003 (AMD Opteron), 2004 (Intel) | the base: all 64-bit instructions, `cmov`, SSE and SSE2 |
| v2 | about 2008 (Intel Nehalem), 2011 (AMD Bulldozer) | `popcnt`, `cmpxchg16b`, `lahf` and `sahf`, SSE3, SSSE3, SSE4.1, SSE4.2 |
| v3 | 2013 (Intel Haswell), 2015 (AMD Excavator) | `lzcnt`, BMI1 (with `tzcnt`), BMI2 (`mulx`, shifts without flags), `movbe`, AVX, AVX2, FMA, F16C |
| v4 | 2017 (Intel Skylake-X), 2022 (AMD Zen 4) | AVX-512 (F, BW, CD, DQ, VL) |

A level isn't the same as a year. Intel sold Atom, Celeron and Pentium processors without AVX for years after 2013, so v3 excludes some that
are newer than Haswell, and most of Intel's processors for laptops and desktops since 2021 don't have v4.

## What each level would bring us

- **v1.** Counting bits has to be written with shifts, masks and a multiplication. Leading and trailing zeros use
  `bsr` and `bsf`, which leave the result open for zero, so they need a test or a `cmov`. These forms are wanted anyway, since every program has to compile for the default.
- **v2.** `popcnt` is one instruction in place of about 12.
- **v3.** `lzcnt` and `tzcnt` give the width for zero, as our operations do. `shlx`, `shrx` and `sarx` take the count from
  any register, so nothing has to go to `rcx`. `andn` and `mulx` save copies.
- **v3 and v4, vectors.** Nothing here uses vectors yet.

`lzcnt` and `tzcnt` have the bytes of `bsr` and `bsf` with a prefix that old processors *ignore*. A program for v3 on
an older processor doesn't stop. It computes something else. So the theorem has to say what the processor has.

## How it could be built

1. **A target is a set of features**, and a level is a name for a set. The model of the processor already has `Feature`
   ([`lib/x86`](../lib/x86)) and the encoder already takes a list of them (`Portable::baseline(mode, features)`).
2. **The theorem gets a condition**: the processor has the features. **Done**, since the model wants `cmov` by name: `Lines` says that the bytes are
   read as our instructions by each processor that has what the thread may use (`own.features`), and `Loaded` says that the thread may use what
   `Target::usual` has. A second target has to be a parameter of `Loaded` and `Answers`.
3. **Choosing instructions** gets the target as a parameter (`select_code`), and each operation with two forms has a proof for both.
   The rest of the compiler doesn't change.
4. **The test stays**: every line must have bytes that the target's least processor can read, so a form that slips through is refused and not wrong.

## How a user chooses (proposed)

- `heather build --cpu x86-64-v3`, or `cpu = "x86-64-v3"` for a project. Single features are added or taken away with `+popcnt` and `-avx`.
  Both are how Rust does it (`-C target-cpu`, `-C target-feature`).
- `--cpu native` asks this processor what it has. The output then says which features it found, so that a build can be repeated.
- The command always prints the line for the level that it used, also for the default.
- Later: two versions of one function in one program, chosen when it starts by asking the processor.

## Other processors

`Target` would also name them, such as `aarch64`. The word code of [section 10](../docs/native/compiler-design.md) doesn't know registers, but
its instructions have the shape of x86 (`d := d op b`, an operand in memory). What can be shared is the flows, the test of a plan, the
planner and the layout, which take the instructions as a parameter. The frame, the instructions, their proofs and the convention
belong to each processor. This is a project of its own.

**Done when** a user can choose v2 and v3, the theorem says what the processor needs, and counting bits and zeros use the
short forms there.
