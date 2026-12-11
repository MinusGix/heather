# float-conformance: the float library against processors

`lib/std/num/float` proves its executable rounding against its own
specification (`RoundsTo`), but nothing in those proofs says the
specification is IEEE 754. A wrong tie rule or zero-sign clause that is
still unique and monotone would pass. These tools compare the library with
what processors actually compute (`issues/float-conformance-vectors.md`).

Two sources of vectors, one format (`source op format mode a b c expected`,
tab-separated, operands and result as hex bit patterns):

- **`host_vectors.c`** runs on the machine at hand. Every result comes from
  one SSE, FMA or F16C instruction through its intrinsic, under each of the
  four MXCSR rounding modes, exceptions masked, DAZ and FTZ clear. The
  operands are a 44-value grid per format on the edges: signed zeros, the
  subnormal range and its boundary, values one unit and half a unit in the
  last place apart, the overflow threshold, infinities and a NaN. Operations:
  add, sub, mul, div, sqrt and fma at binary32 and binary64, and the
  conversions among binary16, binary32 and binary64.
- **`corpus_vectors.py`** reads the hardware observations in
  [SequentAI/x86-hol](https://github.com/SequentAI/x86-hol) (recorded on a
  different processor, with the instruction bytes and machine state of each
  run) and takes a vector from each one that runs a single arithmetic
  instruction. Those vectors are Sequent's data under its BSD 3-Clause
  licence: they are used for sweeps and are not checked in.

`gen_probes.py` turns vectors into Heather: lists of booleans for
`heather eval` (a sweep), or `refl` theorems for the kernel. Its header
states the one thing a probe trusts beyond the processor, the reading of an
IEEE bit pattern as a library value.

## Running it

```bash
scripts/float-conformance/run host /path/outside/the/repo
```

```bash
scripts/float-conformance/run sweep /path/outside/the/repo/host.tsv /path/outside/the/repo/sweep
```

```bash
scripts/float-conformance/run probes /path/outside/the/repo
```

- `host` compiles the generator and writes `host.tsv` (about eighty
  thousand vectors).
- `sweep <vectors.tsv> <outdir> [stride]` evaluates the library on the
  vectors, or on every `stride`-th one, and reports per operation how many
  agree, which differ, and which got no answer. It is an untrusted
  evaluation and resumes where it stopped. Addition, subtraction,
  multiplication, fused multiply-add and conversion cost milliseconds a
  vector at any operands (`PER=64` keeps process starts from dominating).
  Division and square root at binary32 are the slow part, seconds for some
  vectors (`issues/float-ops-evaluate-at-binary64.md`).
- `probes` rewrites `lib/_tests/std/num/float/hardware_tests.hthr`, the
  sample the kernel checks on every library sweep: for each operation and
  format, a few host vectors of each kind of outcome (an invalid operation,
  a NaN passed on, overflow, a division by zero, a zero result, a subnormal
  one, an infinite operand, any other), evenly spaced so that the four
  rounding modes all appear.
- `corpus <cases.json> <workdir>` writes `corpus.tsv` from the `cases.json`
  that `scripts/hol-import/run replay` leaves under its work directory.

## Comparing environments with each other

A compiled program is run on whatever the user has: a processor of either
vendor, QEMU's user-mode emulation, Rosetta in a Linux container on a Mac.
`env_vectors.c` prints what the environment it runs in computes, result and
MXCSR status flags, for the same grid and for the operations emulators are
known to get wrong (MIN and MAX, conversion to integers out of range,
compares, two different NaN operands, a signalling NaN), once with DAZ and
FTZ clear and once with them set. `env_diff.py` compares two such files. No
model is involved, Heather's or anyone's: where two environments differ, a
theorem about compiled code must either not depend on the answer or say
which environment it is about.

```bash
scripts/float-conformance/run env /path/outside/the/repo qemu-x86_64 -cpu max
```

The binary is static, so for an environment this machine cannot run (a Mac),
copy `env_vectors` there, run it twice (`env_vectors > other.tsv`,
`env_vectors daz > other_daz.tsv`) and compare with `env_diff.py`.

What it found on first use, an Intel Xeon against `qemu-x86_64` 8.2.2
(238,256 rows a side):

- With DAZ and FTZ clear, every result agrees except when both operands are
  NaNs with different payloads (480 rows): the processor returns the first
  operand's, QEMU the one with the larger significand. Every status flag
  agrees except the denormal-operand flag, which QEMU never sets (39,064
  rows). Rounding, overflow, underflow, MIN and MAX, the integer
  conversions and the compares agree everywhere.
- With DAZ and FTZ set, QEMU also differs in MIN and MAX of a denormal
  (the processor returns the chosen operand as a zero of its sign, QEMU
  returns its bits) and in the binary16 conversions (the processor ignores
  both modes there, QEMU applies them): 5,715 more rows.

## What is and is not checked

- Addition, subtraction, multiplication, fused multiply-add and the
  conversions go through the operations themselves (`Float::add`, `sub`,
  `mul`, `fma`, `convert`) at binary16, binary32 and binary64, special
  values and signed zeros included. A NaN result is matched by `is_nan`:
  the library has one NaN and no payloads.
- Division and square root go through `Float::div` and `Float::sqrt` at
  binary32. At binary64 they are left out: they do not evaluate there yet
  (`issues/float-ops-evaluate-at-binary64.md`).
- Exception flags are not compared: the library's operations return a value,
  not a status word.
- DAZ and FTZ are outside IEEE 754; corpus observations that set them are
  skipped.
