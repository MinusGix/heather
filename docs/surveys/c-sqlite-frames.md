# When the function disappears from SQLite

**Follow the writes inside the caller.** All eight builds of SQLite 3.55.0
in this experiment removed `sqlite3Put4byte` as a standalone symbol. In
the write-ahead log (WAL), GCC put the work in `walEncodeFrame`. Clang
inlined that function too. Heather proves the first two field writes from
the actual entry of the surviving function in every build. The proof
covers all pairs of 32-bit inputs. It ends just after the eighth byte has
been written.

The [measurements](c-sqlite-frames.csv) include the addresses, bytes,
expanded definition hashes and theorem names. The [other experiments](c-source-survey.md)
include whole functions in zlib and libuv. This one answers a question
that looking for a symbol of the same name cannot answer.

## What a real client saw

SQLite's [file format](https://sqlite.org/fileformat.html#walformat)
specifies a 32-byte WAL header followed by frames. Each frame has a
24-byte header and one page. The first four bytes of the frame give
the page number, most significant byte first. The next four give the
database size in pages for a commit, or zero otherwise.

The [client](../../examples/c/sqlite_client.c) creates a database with
4,096-byte pages, enables WAL, disables automatic checkpointing, creates
a table and inserts 42. It checks a query for that value, the page count
and the WAL while the database is open. All eight executables saw these
three frames.

| Frame | First eight bytes | Page | Database size |
| ---: | --- | ---: | ---: |
| 1 | `00 00 00 01 00 00 00 00` | 1 | 0 |
| 2 | `00 00 00 02 00 00 00 02` | 2 | 2 |
| 3 | `00 00 00 02 00 00 00 02` | 2 | 2 |

This exercises the feature end to end, including Windows executables
under Wine. The theorem below is independent of which particular values
occurred in the test. SQL execution, checksums, writes to the filesystem,
persistence and recovery all remain outside the theorem.

## Two different C programs in the same file

In this amalgamation, line 39819 begins a conditional implementation.
On little-endian x86-64, SQLite's `GCC_VERSION >= 4003000` test succeeds
with GCC 14. Clang 22 advertises GNU compatibility with an older version
and takes the fallback. Heather reads the exact two [expanded definitions](../../examples/c/sqlite/inputs.hthr).
They are 128 bytes with GCC and 157 with Clang, including whitespace
and any line markers. Their hashes were stable across both operating
systems and both configurations.

* **GCC** initializes a fresh local `u32 x` with
  [`__builtin_bswap32(v)`](https://gcc.gnu.org/onlinedocs/gcc/Byte-Swapping-Builtins.html)
  and calls `memcpy(p,&x,4)`. The [model](../../examples/c/store/word_copy.hthr)
  gives the temporary a different allocation identity, writes its
  little-endian representation and reads it while live. The copy has a
  contract. The imported byte-copy loop witnesses that a computation
  satisfying the contract exists.
* **Clang** stores the results of shifting by 24, 16, 8 and 0, each
  converted to an unsigned byte. The [proof](../../examples/c/store/put32.hthr)
  follows the assignments from the source reader. Previous contents of
  the destination can be uninitialized.

The [common contract](../../examples/c/contract/network.hthr) applies to
a writable four-byte region, including an unaligned one. The bytes can
be read back as the original word in big-endian order. Other live bytes
agree with the input. The temporary in the GCC expansion is private to
the call.

At lines 69240–69241 in `walEncodeFrame` the reader sees the following
two adjacent statements.

```c
sqlite3Put4byte(&aFrame[0], iPage);
sqlite3Put4byte(&aFrame[4], nTruncate);
```

The [call semantics](../../examples/c/sqlite/calls.hthr) lets each
statement use either C definition or [a Heather word store](../../examples/c/store/writer.hthr)
using byte reversal. For **all nine combinations**, a run exists and
every such run gives the same caller-visible memory. This is a way to
replace one call while reasoning about the next. Changing a linked
definition would have no effect on a call that has already been inlined.
To deploy a replacement here, change the build and recheck the new code.

## Check what actually executes

The [range selector](../../examples/c/sqlite_ranges.py) requires the
compiler catalogue and the selected source lines to agree. It uses
the local symbol of the enclosing definition. It checks the object
offset reported by `nm` against `objdump`, rules out relocations near
the selected bytes and reads them from the file. It checks equality
with the bytes at the symbol in the **linked** ELF or PE executable.
The instruction listing is for inspection. The theorem uses the raw
byte string, Heather's decoder and the x86 thread model.

| Target and compiler | Start at | Bytes | Instructions | What the prefix does |
| --- | --- | ---: | ---: | --- |
| Linux GCC | `walEncodeFrame` | 14 | 5 | Two swaps and two stores through R8 |
| Windows GCC | `walEncodeFrame` | 32 | 12 | Save five registers and find the fifth argument at entry RSP + 40 |
| Linux Clang | `walWriteOneFrame` | 82 | 28 | Save six registers and write eight bytes at entry RSP − 72 |
| Windows Clang | `walWriteOneFrame` | 89 | 31 | Save eight registers and write eight bytes at entry RSP − 88 |

Both configurations use the same prefixes for each row. The
[entry calculation](../../examples/c/sqlite/entry.hthr) includes the
loads preceding the writes. Clang reads `pgno` at offset 48 in `PgHdr`.
The proof needs readable memory at earlier loads, including `pData`
at offset 8 and `pWal` at offset 0. It tracks the 32 bits of
`nTruncate` passed to the inlined code. The two field values enter the
source model as unsigned words. SQLite's surrounding signed arithmetic
and semantic constraints on page numbers are separate obligations.

[Agreement](../../examples/c/sqlite/agreement.hthr) relates the machine
memory after the last store to every run of the two parsed calls. The
[frame property](../../examples/c/sqlite/effect.hthr) covers raw bytes
outside the eight writes, relative to memory **after** the register
saves. Each [save](../../examples/c/sqlite/save.hthr) is itself an
explicit eight-byte write. There is also a [constructed execution](../../examples/c/sqlite/exercise.hthr)
for every pair of words and arbitrary initial register and memory
contents. It supplies a live, initially uninitialized 24-byte header at
the address in the actual calling convention, space for the saves,
readable fields and the linked code. This checks that the premises
admit every input pair.

The machine proof does not assume that the compiler respected those
two writes. The origin of the code, the build, extraction of byte
ranges, selection of the source sites, the identification of their
inputs with live machine values and the
[compiler probes](../../examples/c/sqlite_probe.inc) are still trusted.
The probes check the chosen data model, typedefs, field offsets and
function types. Preprocessing, name binding outside the selected
statements, the meaning of the builtin and the `memcpy` contract are
part of that boundary. The optimization leaves no independently
callable `sqlite3Put4byte`. Neither enclosing function is certified
through its return.

## How far a mechanical search got

The source is the unmodified `sqlite3/sqlite3.c` and `sqlite3.h` in
[libsqlite3-sys 0.41.0](https://crates.io/crates/libsqlite3-sys/0.41.0).
This is the SQLite 3.55.0 amalgamation distributed to users of the Rust
binding. It has 276,609 lines. The library and header agree on source
ID `2026-12-07 14:18:39 c63252be05c68d554991a6c822b67595ea358916c16f2c27d1c611000e56a985`.
The [build script here](../../examples/c/sqlite_build.py) pins both
file hashes. The `bundle` column of the results uses 18 common
definitions from [the crate's build script](https://docs.rs/crate/libsqlite3-sys/0.41.0/source/build.rs)
and `HAVE_LOCALTIME_R` on Linux. It is a C compilation with those options.
It does not run Cargo or claim to reproduce the dependencies of a
particular Rust application.

| Target | Options | Definitions per compiler | GCC with same-name symbol | Clang with same-name symbol |
| --- | --- | ---: | ---: | ---: |
| Linux | Default | 2,685 | 1,474 | 1,612 |
| Linux | Bundle | 3,836 | 2,004 | 2,181 |
| Windows | Default | 2,688 | 1,475 | 1,613 |
| Windows | Bundle | 3,839 | 2,008 | 2,183 |

A symbol count measures discoverability. It says nothing about semantic
agreement. The general Clang reader proposed **one** procedure here,
`sqlite3Put4byte`, in each configuration. It has no own symbol in any
of them. The GCC catalogue uses `-aux-info`. Clang rejected all four
GCC expansions even after relaxing its warning policy. Examples include
`_Float32` in Linux headers and a definition of `__rdtsc` in the
MinGW compiler headers. That is why the GCC experiment uses the exact
GCC bytes and a separate reader for the word-copy form.

The size of the file also exposed repeated traversal of the Clang
tree. [Indexing declarations](../../examples/c/read.py) cut the Python
inventory pass for the Linux default case from 231.327 to 3.735 CPU
seconds on this machine for the same 2,685 rows. This excludes running
the compiler, loading the AST and checking any proofs.

### Selecting one helper

There is a second cost before the inventory starts. Keeping an entire
Clang tree in Python can take gigabytes for the sake of one definition.
The [reader](../../examples/c/clang_index.py) writes a single temporary
JSON file, scans its top-level array, then seeks back by byte offset.
It keeps declaration IDs from the same Clang invocation. Name lookup
alone could conflate earlier and later declarations.

We loaded `sqlite3Put4byte` with `--prove-as write_be32` in a fresh
Python process per run. The table gives peak resident memory for that
process on Linux in MiB. It omits Clang's memory. The temporary file
contains the complete JSON dump. The Python figures include the expanded
input and generated module in memory. They exclude Heather checking
and replay.

| Target | Top-level declarations | Extra reads | Whole tree | Indexed | Temporary file |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux | 7,900 | 2 | 1,449 | 206 | 619 |
| Windows GNU | 29,179 | 2 | 2,170 | 195 | 867 |

Both methods generated byte-for-byte identical proofs and the same
declaration evidence. We also ran a separate comparison on **every**
definition in each dump, including unsupported ones. All 2,685 Linux
and 2,688 Windows inventory rows matched the earlier whole-tree reader
(`19dbd5275`). The index still decodes every declaration. It uses
temporary storage to reduce peak memory. This does not guarantee a
speedup. For the Linux target the whole-tree run used 10.5 seconds of
Python CPU time and the indexed run 16.0. For the Windows target they
used 20.9 and 12.9 seconds respectively. Each is a single run.

### Loading the GCC version

Clang did not accept the complete GCC expansions on these builds.
The [GCC route](../../examples/c/gcc_load.py) used the very same
3,521,712 bytes on Linux and 7,395,024 on Windows as the earlier
experiment, checked by file comparison. No Clang command ran.
GCC listed 2,685 and 2,688 main-file definitions respectively.
In each, `-aux-info` located `sqlite3Put4byte` at line 39,819.

| Input | Half-open byte range in the expansion | Typedef selected before the function |
| --- | --- | --- |
| Linux | [580290, 580418) | `typedef unsigned int u32;` |
| Windows GNU | [4518105, 4518233) | `typedef unsigned int u32;` |

Heather parses the typedef and the entire 128-byte definition.
[`ViaCopy`](../../examples/c/contract/network.hthr) checks both
existence of an execution and the effect of every permitted copy.
This needs four writable bytes, a fresh identity for the local,
the little-endian word model, the meaning of `__builtin_bswap32`
and the copy contract. The two standalone checks replayed 5,973
entries each. This is a proof about the expanded definition. The
instruction prefixes in the enclosing functions require the
separate checks above.

[Comparing the two saved imports](../../examples/c/compare.py) in a
single proof produced 5,962 entries per target. The result checks
that the name and storage class match. It derives the type environments
from the selected typedefs again, checks the two different C programs
and uses [`Network`](../../examples/c/contract/network.hthr) to
compare memory at every address after either one. No C compiler runs
in this last step.

As a control we used a smaller file and changed only a build flag,
from `-DCOUNT=4` to `-DCOUNT=3`. [The test](../../examples/c/check.py)
accepts the modified procedure as input and refuses the four-byte
postcondition. A successful import alone would miss this change.

## Repeat it

Build the checker as in the [example guide](../../examples/c/README.md).
Use a trusted source tree and toolchain. The original measurements used
GNU17 defaults, GCC 14.2, Clang 22.1.8, MinGW-w64 GCC 14 and Clang with
`--target=x86_64-w64-windows-gnu`. All use `-O2`. Linux adds `-fPIC`.
The Windows client runs under Wine. There is no `cl.exe` or Microsoft
SDK result in this experiment.

To get the same input from the [crate archive](https://static.crates.io/crates/libsqlite3-sys/libsqlite3-sys-0.41.0.crate)
in a new directory, use its SHA-256 from the
[crates.io index](https://index.crates.io/li/bs/libsqlite3-sys).

```sh
mkdir target/sqlite-input
curl -fsSL https://static.crates.io/crates/libsqlite3-sys/libsqlite3-sys-0.41.0.crate -o target/sqlite-input/lib.crate
echo "7afda52a0fe64b054cb7027592478e1121f85e3a81cb767e9920eeb4578572aa  target/sqlite-input/lib.crate" | sha256sum -c -
tar -xzf target/sqlite-input/lib.crate -C target/sqlite-input libsqlite3-sys-0.41.0/sqlite3
DB_SOURCE="$PWD/target/sqlite-input/libsqlite3-sys-0.41.0/sqlite3"
```

Start with Linux. Set `CLANG` to the installed Clang and use new output
directories. These commands create the compilation databases and also
exercise the ordinary reader on the bytewise version.

```sh
python3 examples/c/sqlite.py "$DB_SOURCE" --out target/c-frames-linux --prove
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-linux/default/clang/compile_commands.json \
  --build-warnings --load target/c-frames-read-linux --prove-as write_be32
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-linux/default/gcc/compile_commands.json \
  --gcc-info --load target/c-frames-gcc-linux --prove-as write_be32
python3 examples/c/compare.py target/c-frames-read-linux target/c-frames-gcc-linux \
  --rule write-be32 --out target/c-frames-pair-linux
python3 examples/c/sqlite_checks.py target/c-frames-linux --out target/c-frames-controls
```

The build warning option retains the compiler diagnostics. With different
warning flags even the unmodified Clang expansions can fail a stricter
syntax check. Use `MINGW_CC` and `WINE` for the cross compiler and runner.
Set `CROSS` to a MinGW-w64 sysroot for Clang.

```sh
python3 examples/c/sqlite.py "$DB_SOURCE" --out target/c-frames-windows --prove \
  --windows --sysroot "$CROSS"
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-windows/default/clang/compile_commands.json \
  --build-warnings --load target/c-frames-read-windows --prove-as write_be32
python3 examples/c/read.py "$DB_SOURCE/sqlite3.c" sqlite3Put4byte \
  --database target/c-frames-windows/default/gcc/compile_commands.json \
  --gcc-info --load target/c-frames-gcc-windows --prove-as write_be32
python3 examples/c/compare.py target/c-frames-read-windows target/c-frames-gcc-windows \
  --rule write-be32 --out target/c-frames-pair-windows
python3 examples/c/sqlite_report.py target/c-frames-linux target/c-frames-windows \
  --out target/c-frames-report
```

<details>
<summary>Repeat the memory measurement on a Linux host</summary>

Run the two `read.py` commands above first. Use only your own receipts,
since this repeats the recorded Clang command. Each process starts
with the expanded input and parses it once, using either the full
tree or the index. It verifies the generated module, declaration evidence
and diagnostics before printing Python's peak KiB and CPU seconds.
The indexed run also prints the dump size, declaration count and reads.

```sh
for system in linux windows; do
  for mode in full index; do
    PYTHONPATH=examples/c python3 - "target/c-frames-read-$system" "$mode" <<'PY'
import contextlib, json, resource, sys, tempfile, time
from pathlib import Path
from read import Index, TARGETS, invoke, load

base = Path(sys.argv[1])
rec = json.loads((base / "receipt.json").read_bytes())
target = next(k for k, v in TARGETS.items() if v == rec["target"])
data = (base / "expanded.i").read_bytes()
indexed = sys.argv[2] == "index"
start = time.process_time()
with (tempfile.TemporaryFile() if indexed else contextlib.nullcontext()) as fp:
    diag = {}
    if indexed:
        invoke(rec["parse"], data, diagnostics=diag, output=fp)
        tree = Index(fp)
    else:
        tree = json.loads(invoke(rec["parse"], data, diagnostics=diag))
    actual, info = load(tree, target, "sqlite3Put4byte", data, None, "write_be32")
    assert actual.encode() == (base / "loaded.hthr").read_bytes()
    assert all(rec[k] == v for k, v in {**diag, **info}.items())
    if indexed:
        print(fp.seek(0, 2), len(tree.ranges), tree.reads)
print(base.name, sys.argv[2], resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, round(time.process_time()-start, 3))
PY
  done
done
```

</details>

Open `index.html` locally for the instruction comparison. Inspect
`receipt.json`, `frames.hthr` and `frames.k1` under each build root
for the actual inputs and claims. Each group of four builds checked
21,904 declarations. Arena replay completed all 29,674 entries with
zero axioms. Repeating both Clang default loads with the unsigned
typedef reader checked 4,943 declarations and 5,952 arena entries each.
Those numbers count dependencies too. The
[small reference checker](../../issues/small-kernel-c-loops.md) still
runs out of fuel on individual proofs.

The [controls](../../examples/c/sqlite_checks.py) recheck both Linux
default prefixes. Changing the copy length to three, the second offset
to three or the first shift to 16 fails at the source claim. Changing
`bswap esi` to the valid instruction `bswap edx` fails at the machine
claim. A new compiler that emits even a correct new sequence needs
a new comparison before it can get a verdict.
