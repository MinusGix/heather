---
title: A check maps about 1 GiB of address space per kernel worker, so the default eight meet the dev rail on reservations
status: open
labels: [performance,infrastructure]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

A `heather check` maps about 1 GiB of address space for each kernel
worker, whatever it holds. At the default eight workers a run that holds
1.5 GiB sits at the 8 GiB rail of `--limits dev`, and whether it finishes
is a matter of timing: the same check passed twice and was stopped once
(`error[rail/memory]`, `memory allocation of 8388608 bytes failed`).

Found 2026-12-17 on `scripts/hol-import/run check x86`, when
`isa/x86_64/x86isa_asm.hthr` came to import most of the layer over the
generated x86-64 model ([[isa-model-platform-assumption]]).

## Measured

`isa/x86_64/x86isa_asm.hthr` from source, no cache, `--limits
dev,cpu=900`, sampling `/proc/<pid>/status` once a second, on a 4-core
box:

| `--kernel-workers` | peak mapped (`VmPeak`) | peak resident (`VmHWM`) | threads |
|---|---|---|---|
| 1 | 3.1 GiB | 0.8 GiB | 13 |
| 2 | 4.1 GiB | 0.9 GiB | 16 |
| 4 | 6.1 GiB | 1.1 GiB | 22 |
| 8 (default) | 8.0 GiB, the rail | 1.4 to 1.5 GiB | 34 |

So the mapped size is about 2 GiB plus 1 GiB a worker, and five to six
times what is resident. `MIMALLOC_ARENA_RESERVE=131072` (the knob
[[compile-x86-address-space-margin]] found useful for `compile-x86`) did
not change the eight-worker row.

The run is no faster at eight workers than at four on that box, and one
worker costs about a third more wall time; most of the time is
elaboration.

## Why it matters

The `dev` rail is on address space, so it is spent on reservations. The
default worker count is the one a checkout's unflagged run takes, and the
files that meet the rail are the ones with large import closures, which is
where the ISA layer is heading.

## Workaround in place

`scripts/hol-import/run check` passes `--kernel-workers 4` for the files
under `isa/`. Across the sixteen of them at that setting no check maps
more than 6.1 GiB or holds more than 1.2, and the mapped size takes only a
few values (2.1, 5.1 and 6.1 GiB), as a reservation made a gigabyte at a
time would.

## Directions

- Find what maps the gigabyte: a per-thread allocator arena that is
  reserved whole, or term storage each worker keeps for the run.
- If it is reservation only, either cap it per worker or have the rail
  count what is resident.
- Or choose the default worker count from the rail in effect.
