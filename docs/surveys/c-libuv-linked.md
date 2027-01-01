# Loading the linked libuv library

[Look up any function](c-libuv-linked.csv) · [Earlier body and frame checks](c-libuv-coverage.csv) · [Run the reader](../../examples/c/README.md#decode-every-object-in-one-libuv-build)

The same **1,397 C definitions** used for the source comparison give
**1,071** cases with a checked machine program from both GCC and Clang.
The useful next question for each pair is which C contract the two
programs satisfy. A decode supplies the instruction list and links it
to the input bytes. A behavior proof must still run those instructions
under a stated memory, ABI and service contract.

## What can I load?

A key is the platform, path under `src/` and exact name. The two
compilers agree on the set of source keys for these libuv 1.52.1
builds. We count a match only within the same translation unit.

| Source definitions | Both | GCC only | Clang only | Neither | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64 | 514 | 12 | 10 | 153 | 689 |
| Windows x64, MinGW-w64 | 557 | 8 | 17 | 126 | 708 |
| **Total** | **1,071** | **20** | **27** | **279** | **1,397** |

On 605 of the 2,794 compiler sides there is **no same-name text
symbol**. Inlining, elimination and renaming are possible reasons.
Those cases need a different way to locate the code. The linked reader
found ranges on all 139 sides previously marked `No range`. Among the
1,071 matched pairs, 56 have identical SHA-256 digests of the selected
linked bytes. A difference can be as small as one displacement or a
padding choice. Neither digest result decides C behavior.

The [body and frame comparison](c-libuv-coverage.csv) covered 144
compiler sides with a body proof and 44 more with a frame proof alone.
All 188 have a linked range. Another **2,001** sides now have a range
without either verdict in that earlier comparison. Later studies such
as [the libuv queue](c-libuv-queue.md) have their own scope and can
overlap these counts.

## Which code did the checker actually see?

Each build links every library object explicitly to a small client.
We used the [ordinary text name selection](../../examples/c/lift.py)
on each object, including local functions. It selects unique defined
`T` and `t` names other than those starting with `.` or `$`. There are
128 additional platform, file and name keys outside the source table,
including GCC cold paths and definitions from headers. Six occur in
both compilers. This adds 134 ranges to the 2,189 source matches.

| Build | Objects | Ranges | Source matches | Instructions | Bytes | Relocation fields | Changed bytes | Proof modules |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux GCC | 35 | 598 | 526 | 31,479 | 122,826 | 2,963 | 9,716 | 58 |
| Linux Clang | 35 | 524 | 524 | 28,042 | 105,230 | 2,623 | 8,365 | 53 |
| Windows GCC | 37 | 618 | 565 | 46,844 | 192,560 | 4,088 | 13,030 | 70 |
| Windows Clang | 37 | 583 | 574 | 38,941 | 155,823 | 4,086 | 12,706 | 61 |
| **Total** | **144** | **2,323** | **2,189** | **145,306** | **576,439** | **13,760** | **43,817** | **242** |

Every selected name decoded. The two builds of `win/snprintf.c`
supplied no selected names. Byte and instruction counts sum intervals.
ELF supplies symbol sizes. The COFF result is a bounded interval and
may include alignment padding. Totals include instructions on paths
that may be unreachable. Libraries supplied by the OS, startup code
and symbols introduced solely by the linker are outside this inventory.

The [early experiment](c-libuv-decoded.md) used only the twelve shared
files, or 48 objects. We matched their object hashes, file names,
platforms, compiler groups and all 571 symbols. It decoded 204 before
linking. With link evidence, all 571 decode. That includes 350 previously
blocked by relocation and 17 other skips. In both Linux links the
checker also handles a [linker rewrite](c-libuv-relaxation.md).

## From the table to a proof

| Example | Linux GCC | Linux Clang | Windows GCC | Windows Clang |
| --- | ---: | ---: | ---: | ---: |
| `uv_loop_init` | 191 | 162 | 205 | 144 |
| `uv_async_init` | 80 | 79 | 29 | 29 |
| `uv__work_done` | 68 | 66 | 68 | 66 |
| `uv_mutex_lock` | 6 | 7 | 2 | 2 |
| `uv_mutex_unlock` | 6 | 7 | 2 | 2 |
| `uv_spawn` | 585 | 392 | 832 | 363 |

These are instruction counts for the unmodified library. For example,
look up `uv__work_done` under `src/threadpool.c`. Each compiler's
`proof` column locates `objects/threadpool.c/<proof>.hthr` inside
its output. The `entry` column is the namespace of `checked`, `program`
and `installed`. Separate links, including a replacement implementation,
need independent address and relocation checks.

* [Reloc::Decoded](../../examples/c/object/relocated.hthr) relates
  the object, selected interval, relocation values, assembled bytes
  and decoding under the recorded features. Disassembly supplies
  proposals. A program theorem requires sound machine rights, CPU
  support and either the bytes at the stated address or an installation
  hypothesis. It permits a common load bias.
* The 242 generated modules replayed in the arena kernel with zero
  axioms, unfinished entries or dependencies on unfinished entries.
  We have no corresponding full reference-kernel result. A proof
  about one range does not certify its callees or the linker's choice
  of provider. The object selection, supplied symbol addresses,
  comparison with the executable and source-name join remain external.
* [The inventory command](../../examples/c/linked_inventory.py)
  checks identities and saved evidence before joining. It reads
  trusted local receipts. Run the decoder in fresh directories for
  fresh replays. In the CSV, `source=False` retains extra names and
  `decoded=neither` retains C definitions with no matching range.
