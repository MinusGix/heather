---
title: Keep the native procedure body proof inside the development limits
status: closed
labels: [native,performance,testing]
area: heather-in-heather
milestone: [hih-pl-source]
created: 2026-12-14
updated: 2026-12-16
---

The cycle-aware ELF loader reaches `Target::procedure_body_runs`
(`lib/native/native_compile_correct.hthr:1391 @ 644c959f2`), then a release
run with item timings exhausted the 8 GiB address-space limit. The last open
item and the rail diagnostic both named this theorem. The process requested
2,432,696,336 bytes with 7.3 GiB of address space already in use.

## Reproduction

Use an unused output name. The failure occurred with partially warm module
records and the theorem still requiring a check.

```sh
target/release/heather native elf --limits dev,cpu=600 --kernel-workers 1 \
  --cache-dir target/cli-check-images --timings target/module-elf.tsv \
  lib/native/native_cat_executable.hthr cat_source -o target/module-timed-cat
```

Isolate the same theorem in a standalone check and compare with the support
closure used by native ELF probes. Check whether retaining metrics or the
elaboration order contributes to the peak. The diagnostic identifies the
active theorem without establishing the cause.

Success means both the ordinary and timed paths can produce and check the
certificate within the development limits, including a cold proof check.

## Log

- 2026-12-16 — Fixed in `31ec8e7b2`. The activation proof now takes the
  saved frame as a parameter. A separate arithmetic lemma establishes the
  bounds before instantiating the frame, keeping the machine-state terms
  out of the arithmetic solver. No changes to the loader or metrics were
  required. A standalone kernel check with axioms denied passed. With
  dependencies cached and the changed proofs checked afresh, the timed
  release ELF run took 62 CPU seconds and peaked at 612 MiB resident.
  Item times were 21 ms for `activation_runs`, 279 ms for `saved_frame`
  and 51 ms for `procedure_body_runs`. Ordinary and timed runs also
  passed with the default development limits on a warm cache, producing
  byte-identical 2,534-byte executables. The executable echoed a sample
  line.

- 2026-12-14: A separate release run of the same command without item timings and with the standard development limits stopped at 120 CPU seconds. Its diagnostic named `native_compile_correct::Nat::same_as_eq`. That is the active item at the process limit, not a measurement of the cost of that lemma. Neither run completed certificate generation.
