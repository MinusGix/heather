# The float library against processors

`lib/std/float` proves its rounding against its own specification. Nothing in
those proofs says that the specification is IEEE 754: a wrong rule for ties or
for the sign of zero could still be consistent. `run` compares the library with
what a processor computes.

```bash
scripts/float-conformance/run host target/floats
```

```bash
scripts/float-conformance/run sweep target/floats 100
```

`host` compiles `host_vectors.c` and writes 80,416 answers of this machine to
`host.tsv`: add, subtract, multiply, divide, square root and fused multiply-add
on binary32 and binary64, and conversions between binary16, 32 and 64, in all
four rounding modes. The operands are 44 values for each format at the edges:
signed zeros, subnormals, neighbours, ties, the overflow threshold, infinities
and a NaN. Each answer comes from one SSE, FMA or F16C instruction.

`sweep` computes the same with the library, here for one vector in a hundred,
and lists every disagreement. All of them take a few minutes. The kernel
evaluates the terms, but nothing is proved.

- What it trusts beside the processor is `value` in `run`, which reads bits as
  a value of the library.
- The library has one NaN, so any NaN matches any other.
- Exception flags aren't compared, since the library returns a value only.

Last result, 2026-12-24, on an Intel Xeon: all 80,416 results
agree, in half a minute on four cores.

## Comparing environments with each other

`run env DIR COMMAND...` compares this processor with an emulator, without
Heather: results and MXCSR flags of the same operands, and of operations that
emulators are known to get wrong (MIN and MAX, conversion to integers out of
range, compares, two different NaNs, a signalling NaN), with DAZ and FTZ clear
and set. Where two environments differ, a theorem about compiled code must not
depend on the answer, or say which environment it is about.

```bash
scripts/float-conformance/run env target/floats qemu-x86_64 -cpu max
```

The program is static. For a machine that can't run this script, copy
`env_vectors` there, run it with and without `daz`, and compare the outputs with
`env_diff.py`.

An Intel Xeon against `qemu-x86_64` 8.2.2, 238,256 rows for each setting:

- With DAZ and FTZ clear, results differ only when both operands are NaNs with
  different payloads (480 rows): the processor returns the first one's, QEMU the
  larger one's. QEMU never sets the flag for denormal operands (39,064 rows).
- With both set, QEMU also differs in MIN and MAX of a denormal and in the
  binary16 conversions (5,715 more rows).
