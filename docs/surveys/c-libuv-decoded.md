# Decoding existing libuv objects

**Update** — [The linked version](c-libuv-linked.md) decodes every
one of these 571 symbols and extends the experiment to 2,323 ranges
including the platform directories. The figures below refer to
unrelocated objects.

31 December 2026. [Every symbol and its evidence](c-libuv-decoded.csv)
comes from the same [libuv 1.52.1 builds](../../examples/c/README.md#repeat-the-libuv-experiment)
used for the [comparison by C definition](c-libuv-coverage.csv).
We tried **all twelve source files directly under `src/`**, with no
preselection by size or C construct. This excludes the platform
subdirectories. We kept all ordinary text names returned by
[the inventory](../../examples/c/lift.py), including local names,
split-out cold paths and names with no new declaration in the C file.

| Build | Names | Decoded | Instructions | Direct targets | Relocation in the way | Other skips |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux GCC | 145 | 51 | 1,155 | 204 | 85 | 9 |
| Linux Clang | 137 | 49 | 1,020 | 180 | 87 | 1 |
| Windows GCC | 149 | 56 | 1,549 | 251 | 86 | 7 |
| Windows Clang | 140 | 48 | 944 | 145 | 92 | 0 |
| **Total** | **571** | **204** | **4,668** | **780** | **350** | **17** |

There are 97 combinations of platform, file and name with checked
instructions from both compilers, and ten more with one. Each of the
204 has a same-name match in that build's inventory of C definitions.
Fourteen have local linkage. The Windows counts include alignment
padding. For example, the GCC `uv__strscpy` entry covers 96 bytes.
Win64 unwind information gives a 76-byte range and the remaining
twenty bytes decode as NOPs. The proof only claims a bounded interval
in the section. ELF supplies an exact size.

## What the numbers mean

The [object checker](../../examples/c/object/lift.hthr) accounts for
16,928 bytes across these intervals. Forty generated files replayed
with no axioms, unfinished entries or dependence on an unfinished
entry in the arena kernel. Eight objects supplied no eligible functions.
The other skips are ten ELF names in a different section and seven
COFF names without a unique ordinary function in `.text`. During the
first pass we counted three ELF symbols under relocations because
`nm`'s `T` and `t` don't identify a section. The updated reader checks
the section **before** using the symbol's address. All accepted
proposals and their saved proofs still matched on rereading the files.

Calls to another function and access to constant data can both
need relocation. Some PC-relative branches to nearby functions
need none. In 78 intervals with direct targets, 64 have only internal
targets and 14 also point outside. Of the 780 relative jump and
call destinations, 760 are instruction starts in the selected
interval. The other 20 lie outside. The remaining 126 intervals
have no such transfers. For example, `uv__timer_close` in GCC's
Linux object jumps directly to another function. It is a valid
decode and the [internal-target test](../../examples/c/object/targets.hthr)
is false. This count says nothing about indirect calls or returns.

The [CSV](c-libuv-decoded.csv) separates this from what was already
proved. `prior_proof` joins the earlier [body and frame table](c-libuv-coverage.csv)
by platform, compiler, source and name. The decoder driver first
checks each file against the hashes in the original build inventory.
The CSV join is an index for comparison. It adds no premise to a proof.

| Earlier evidence | Decoded | No decode verdict |
| --- | ---: | ---: |
| Body and frame | 98 | 0 |
| Body alone | 6 | 4 |
| Frame alone | 6 | 0 |
| Neither | 94 | 363 |

The four missing body checks in this pass are `uv_version_string`.
Its address calculation **needs** a relocation. The [string rule](../../examples/c/literal/file.hthr)
handles it and proves a return value. The general decoder stops.
Conversely a decoded function can have no proof about its
termination, reads, stores or result. Do not add 204 to the earlier
body or frame totals.

## What can be reused

Start at `entry` in the proof file. A generated `checked` ties every
instruction to bytes in the same file as the symbol tables and
relocations. `program` turns it into an x86 thread `Program` for any
permitted load address. Its caller supplies sound rights, the held
bytes and the listed CPU features. Thirty-four intervals have such
features. The driver groups up to five instructions for one proof,
and uses the encoder round trip for groups that need it. Trying the
round trip on all the instructions also rejected some legal alignment
encodings. The simpler universal decoder check accepts them. Keeping
the proof of each group separate also let the larger `idna.c` example
elaborate. The whole list and its bytes are checked again after joining.

The success of this approach at decoding does not guarantee that
the resulting terms are cheap to use in symbolic execution. See
[the measured guard example](../../issues/x86-closed-decoder-consumer.md).
For a partial function containing relocations, the [IPv6 study](c-libuv-shift.md)
checks unpatched blocks and the larger linked interval separately.

## Repeat the run

After the [two builds](../../examples/c/README.md#repeat-the-libuv-experiment)
run the following at the repository root with new output paths.
The proof files include the complete input objects and can be large.

```sh
for build in uv-linux uv-win; do
  for cc in gcc clang; do
    python3 examples/c/lift_build.py "target/$build/$cc/extended/inventory.json" \
      "$LIBUV/src" --out "target/decoded-$build-$cc"
  done
done
```

Each `symbols.csv` corresponds to one build. The symbol proofs live
under the source basename. Use the same command with `--reuse` to
reread the objects, rebuild proposed instruction partitions, check
the receipts and hashes and print the CSV to standard output.
This assumes trustworthy local receipts. For an independent proof
check rerun the original command in a fresh directory or replay the
stored wires directly. The explanatory `prior_proof` column above is
the only extra field in the combined CSV.
