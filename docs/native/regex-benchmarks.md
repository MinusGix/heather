# Compiled regexes and lexers

**First release goal** — Give a caller with a fixed token grammar a native
library that returns the winning rule and byte span, with a checked explanation
of why that rule wins. Start with one anchored rule. Make the cost of scanning
an identifier depend on its length and delimiter, even when the caller hands
over the rest of a large file. The first useful test is an eight-byte token
at the front of a megabyte.

## Run the comparisons

From the Heather root on Linux x86-64, use the repository's Rust toolchain,
Python 3, a GNU-compatible C++17 compiler and the RE2 development package
(including its Abseil headers where applicable). The checked generation step
can take several minutes on a cold cache. The benchmark times the generated
machine code. A debug build of the CLI is fine.

```sh
cargo build --locked -p heather-cli --bin heather
scripts/bench-regex > target/regex.csv
```

[The script](../../scripts/bench-regex) accepts `HEATHER`, `CXX` and an optional
`CPU` number for pinning the timed process. It uses pkg-config when available.
For a nonstandard install set `RE2_CFLAGS`, `RE2_LIBS` and `RE2_VERSION`.
Check the exit status before using a CSV. Inspect the assembly, certificates,
checked table data and runner under `target/bench-regex/`. Run the built
`bench` again for repeated measurements of those exact bytes. Regenerate
after source or toolchain changes.

| Row | Operation | Engines |
|---|---|---|
| `valid`, `first_bad`, `last_bad` | Full match of `[a-z_][a-z0-9_]*`, with zero or one `!` | Embedded, generic, handwritten, RE2 |
| `prefix8` | Longest prefix of that language, with `!` at offset 8 | Embedded, handwritten, anchored RE2 |
| `hex` | Full match of `[0-9a-f]+` | Embedded, RE2 |
| `ref` | Full match of `refs/(heads\|tags)/[a-z0-9_/]+` | Generic, RE2 |

The [driver](../../perf/bench/regex/bench.cpp) checks answers on 20,000
deterministic strings, each byte alone and after `_`, and the timed inputs.
A greedy RE2 match at the start has the desired prefix semantics for this
identifier. Ordered alternation in general can choose a shorter match.
The [handwritten Heather loop](../../perf/bench/regex/fast.hthr) is a
diagnostic. It has no regex equivalence theorem. The restricted ref-shaped
expression exercises alternation. Git has its own
[ref rules](https://git-scm.com/docs/git-check-ref-format).

The timer calibrates on warm buffers and reports the median, second-lowest
and second-highest ns per call from nine batches. MB/s uses decimal bytes
and is omitted for early rejections and short prefixes. Never divide an
unread suffix by the scan time. Compare latency on short inputs, including
the public API cost. Record the CPU, affinity, compiler and library versions,
revision and raw CSV. Repeat on the same core before attributing small
differences to an optimization. Measure generation time and code/data bytes
separately.

### Run with rebar

[rebar](https://github.com/BurntSushi/rebar) can compare multiple engines
on the same haystack and verify an independent expected count. Build its CLI
in a separate checkout with `cargo build --release --locked` and put that
checkout's `target/release` on PATH. The commands below use its
[custom suite interface](https://github.com/BurntSushi/rebar/blob/463d00f31887e84c38467805b9e3122c314b9521/BYOB.md)
after running `scripts/bench-regex`.

```sh
suite=target/bench-regex/rebar
rebar measure -d "$suite" -t
rebar measure -d "$suite" > target/regex-rebar.csv
rebar cmp target/regex-rebar.csv
```

The [runner](../../perf/bench/regex/grep.cpp) accepts the
[KLV protocol](https://github.com/BurntSushi/rebar/blob/463d00f31887e84c38467805b9e3122c314b9521/KLV.md)
for the **grep** model. It counts matching lines, including line splitting
in every timing. The three local adapters use the same C++ line loop.
They accept one case-sensitive, anchored, preselected byte pattern each
run. RE2 uses its full-match API. Heather selects a routine or checked table
built ahead of time. Unsupported patterns, flags and models fail explicitly.
No pattern compilation is timed. Results cover this local suite only.

* [Three fixed cases](../../perf/bench/regex/rebar/definitions/lines.toml)
  cover identifiers, hex, restricted refs, CRLF, empty lines and a final
  unterminated line.
* [The source case](../../perf/bench/regex/source.py) extracts ASCII word
  runs from `lib/lang/lexer/*.hthr`, including comments, with repetitions
  preserved. Python computes the expected count. At `fc19428d3360`, 32,382
  of 41,363 candidates matched. Save the emitted haystack hash with results.
  This measures classification of already separated candidates. The cost of
  finding token boundaries needs its own end-to-end measurement.

For broader rebar coverage, select supported patterns from the upstream
suite before tuning. Publish exclusions and generation failures. Add
`count` and `count-spans` only with specified unanchored search, match
priority, non-overlap and empty-match advancement. Use `compile` to measure
from pattern to executable artifact with separate cold and cached numbers.
Capture positions and Unicode modes need their own contracts.

## Starting evidence

[Warm medians](../../perf/bench/regex/epyc.csv) from the script on
`fc19428d3360` plus these benchmark files, AMD EPYC 9V74 VM, vCPU 3,
GCC 14.2 `-O3 -march=native`, Debian RE2 20240702. A dash means the path
was unavailable. The emitted identifier, hex and generic assembly was
unchanged from the earlier exploratory run on `cc9d42495737`.

| Case | Embedded | Generic | RE2 | Handwritten Heather |
|---|---:|---:|---:|---:|
| Identifier, 16 B | 34 ns | 18 ns | 79 ns | 32 ns |
| Identifier, 64 B | 133 ns | 96 ns | 176 ns | 124 ns |
| Identifier, 1 MiB | 418 MB/s | 529 MB/s | 592 MB/s | 231 MB/s |
| Restricted ref, 1 MiB | — | 513 MB/s | 635 MB/s | — |
| First byte invalid, 1 MiB | 2.64 ms | 1.86 ms | 62 ns | 3 ns |
| Prefix of 8 B, 1 MiB | 3.09 ms | — | 80 ns | 21 ns |

[rebar 463d00f results](../../perf/bench/regex/epyc-rebar.csv) from the
same build and CPU, with the default measurement and warmup budgets.
The version suffix `-dirty` records these benchmark and documentation
edits. The SHA-256 of the source haystack was
`fc0bb631aaf1d8b533015fde24940d7ad43b229c2f73039680674fb3728870e2`.

| Grep, median per haystack | Embedded | Generic | RE2 FullMatch |
|---|---:|---:|---:|
| Fixed identifier lines | 305 µs | 210 µs | 960 µs |
| Source words | 677 µs | 607 µs | 1,550 µs |

Short calls look promising. The handwritten loop also shows the danger of
optimizing only for short prefixes. It loses on long positives. Neither
these examples nor the grep suite establishes general search performance.

## What to prove and optimize, in order

1. **Stop on a checked dead state.** Done
   ([issue](../../issues/regex-matcher-dead-state-stop.md)). A *sink* is a
   row that rejects and whose every column leads back to itself
   (`Table::sink`). The generator finds the first one (`Table::find_sink`),
   which in a checked table is the empty language's row. `name_run` and
   `name_scan` then break on reaching its offset. The proof needs neither
   the expression nor a closure argument over sets of rows. A sink leaves
   the walk where it is (`Table::sink_step`, from `step_words` and the
   row's own columns), so the stopped walk ends in the same state as the
   whole walk (`List::for_in_stop`, for any `for` with `break`). The
   scanner's answer also stays put at a sink that rejects
   (`Regex::scan_stays`). `name::code` and `name::scan_code` keep their
   statements, so every theorem stated from them is unchanged. The
   identifier, hex and UTF-8 matchers certify with `EndToEnd` as before.
   The generic routines take the stop offset as a parameter:
   `regex_stop(classes, words, dead, s)` and
   `regex_scan_stop(classes, words, dead, s)` answer what `regex_run` and
   `regex_scan` do wherever a byte never leaves `dead` (and, for the scan,
   its row rejects): `Regex::stop_run`, `Regex::scan_stop_scan`. Every
   table has such an offset, `Table::stop_offset`: its first sink's, or
   else the clamp row's one past the last row, which the layout makes a
   sink too. So `Table::stop_words`, `Regex::native_stop_accepts`,
   `Table::scan_stop_words`, `Regex::scan_stop_denotes` and
   `Regex::scan_stop_bounds` need no premise about the table beyond the
   ones `regex_run` and `regex_scan` already have (`Table::sink_stop_words`
   and `Table::sink_scan_words` state them at any sink). A C caller passes
   the offset that `heather eval --check` prints for
   `name::table().stop_offset()`. `regex_run` and `regex_scan` stay as the
   walks that read every byte, so their callers are unchanged. Both new
   routines certify with `EndToEnd` and closed preconditions.
2. **Measure the change before SIMD.** Measured. On an Intel Xeon
   @ 2.30GHz VM, core 2, Ubuntu RE2 2023-03-01 and GCC `-O3 -march=native`,
   three alternating runs of the same driver gave these medians. "Before"
   is the same commit with `find_sink` answering `None`.

   | Embedded, median | Before | After | RE2 |
   |---|---:|---:|---:|
   | First byte invalid, 64 B | 109 ns | 1.7 ns | 41 ns |
   | First byte invalid, 1 MiB | 2.25 ms | 1.7 ns | 40 ns |
   | Prefix of 8 B, 64 B | 140 ns | 33 ns | 44 ns |
   | Prefix of 8 B, 1 MiB | 2.44 ms | 34 ns | 44 ns |
   | Identifier, 16 B | 28 ns | 27 ns | 54 ns |
   | Identifier, 64 B | 109 ns | 123 ns | 122 ns |
   | Identifier, 1 MiB | 2.24 ms | 2.36 ms | 1.37 ms |
   | Last byte invalid, 16 B | 28 ns | 47 ns | 86 ns |

   Both early-stop gates hold, and the time of an early stop no longer depends on the
   input's length. Long positives lose 5%, within the 10% gate. The per-byte
   compare costs most at short lengths: 13% at 64 B, and 20 ns when the stop
   is taken on the last byte. The code grew from 2,714 to 2,728 bytes. The
   emitted loop reads each inline table by jumping over it, narrows the
   loaded byte twice and keeps a bounds guard that the class map's length
   already settles. Those costs belong to the next step and to the code
   generator, not to the stop.

   The generic routines, measured in one run of the script
   ([raw CSV](../../perf/bench/regex/xeon-stop.csv)) on an Intel
   Xeon @ 2.10GHz VM, core 2, Ubuntu RE2 2023-03-01, GCC `-O3 -march=native`. "Generic" is
   `regex_run` and "stop" is `regex_stop`; for `prefix8` it is
   `regex_scan_stop`, and the generic column is empty because
   `regex_scan` is not in the driver.

   | Generic, median | Generic | Stop | Embedded | RE2 |
   |---|---:|---:|---:|---:|
   | First byte invalid, 64 B | 94 ns | 2.5 ns | 1.9 ns | 48 ns |
   | First byte invalid, 1 MiB | 1.96 ms | 2.5 ns | 1.9 ns | 48 ns |
   | Prefix of 8 B, 64 B | — | 37 ns | 41 ns | 53 ns |
   | Prefix of 8 B, 1 MiB | — | 37 ns | 40 ns | 51 ns |
   | Identifier, 16 B | 19 ns | 31 ns | 35 ns | 64 ns |
   | Identifier, 64 B | 93 ns | 104 ns | 137 ns | 145 ns |
   | Identifier, 1 MiB | 1.95 ms | 2.00 ms | 2.64 ms | 1.63 ms |
   | Restricted ref, 1 MiB | 1.53 ms | 1.57 ms | — | 1.28 ms |

   Both early-stop gates hold for the generic routines too. Long
   positives lose 2%. At 64 B the stop costs 12%, and at 16 B it costs
   12 ns, more than one compare per byte would. The routine grew from
   128 to 146 bytes of code; where the rest goes is for the code
   generator's step 3.

   **Bytes read.** `List::stop_count` counts the passes of a `for` with
   `break` (`List::for_in` over `List::stop_step`), each reading one
   element. The walk answers on that many elements what it answers on all
   of them (`List::for_in_stop_take`), it is at most the length
   (`List::stop_count_len`), and it is at most `k + 1` where the stop test
   holds after the first `k + 1` elements (`List::stop_count_le`). For
   `regex_stop` these are `Regex::stop_reads_take`, `Regex::stop_reads_len`
   and `Regex::stop_reads_le`. `Table::stop_reads_le` and
   `Table::sink_reads_le` state the bound by the table's own state after
   the first `k + 1` bytes (`Table::after`). The scan makes the same passes
   (`Regex::scan_stop_reads`, `Regex::scan_stop_take`). The probes at the
   identifier's layout (lib/_tests/std/text/regex/regex_matcher_tests.hthr)
   show `first_bad` reading exactly one byte and `prefix8` at most nine,
   whatever follows. These count the Heather-level walk's passes, not
   machine instructions. The generated `name_run` and `name_scan` run the
   same `for_in` at their constants, so the counts are theirs too.
3. **Improve the scalar representation.** The measured generic runner was
   128 bytes excluding tables. The 2,714-byte embedded identifier included
   a 2,048-byte class map and two copies of a 256-byte transition table.
   Try shared read-only tables, narrower entries with a checked fit proof
   and removal of redundant narrowing after range guards. Measure each
   independently. Aim first for embedded throughput within 10% of generic,
   then parity with RE2 on the positive cases. Keep a generic fallback
   when specialization or a size budget fails.
4. **Make a lexer someone can use.** Check one automaton for an ordered
   rule set. Return the longest span and earliest rule on ties. Reject
   zero-width token rules or prove progress. Compare complete streams of
   token kinds, spans and errors on real files. Heather's
   [existing lexer](../../lib/lang/lexer/lexer_scan.hthr) already distinguishes
   DEAD, hard FAIL and end of input. The regex measurement says nothing
   about its speed. Preserve those distinctions before claiming a drop-in
   replacement. A long live path followed by fallback to a short token can
   still cause quadratic rescanning. Bound backup or demonstrate a separate
   linear algorithm. A second client could be an ordered CI path policy
   with explicit byte semantics and include/exclude precedence.
5. **Vectorize a justified operation.** Start with a self-loop over a byte
   class. Find the first failing lane, preserve the last accept, and handle
   short tails without overreading. Check the instruction semantics, feature
   dispatch and scalar fallback against the same theorem. A literal filter
   needs a no-false-negatives proof. Track
   [vector support](../../issues/native-vector-instructions.md) separately.

### Proof boundary and prior work

The [table checker](../../lib/std/text/regex/table.hthr) validates proposed
DFAs. [Generic execution](../../lib/std/text/regex/native.hthr) relates the
word walk to the checked language. [Generated matchers](../../lib/std/text/regex/matcher.hthr)
also expose longest-prefix theorems. [UTF-8 translation](../../lib/std/text/regex/utf8.hthr)
connects scalar expressions to bytes. These facts make it possible to change
a representation without changing what the public rule means.

Keep source-level results separate from what the CLI reports for each emitted
routine. The exploratory certificates covered the reflected program.
The generic runner had a closed reflected precondition on well-coded inputs.
Embedded routines and probes had caller obligations. Before claiming a linked
library proof, establish [source agreement](owned-native-cli.md#agreement-with-the-heather-source),
discharge the ABI and memory premises and check the linked code and table
bytes. Checked evaluation of the lists does not verify the Python conversion
or the C++ caller.

[HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/01abca4c9a7ebc9bb974dcc0f73d76e405606f40/examples/formal-languages/regular)
already has proof-producing derivative construction.
[CakeML grep](https://github.com/CakeML/cakeml/blob/7babc3d091ea644e651f0b3835c7a2d336ac306c/examples/compilation/x64/proofs/grepProofScript.sml)
reaches x64 for a whole program.
[lean-regex](https://github.com/pandaman64/lean-regex#formal-verification)
addresses captures and match selection. Heather's proposed contribution is
an embeddable, competitively timed lexer with a checkable choice of rule and
span across multiple generated implementations.

### Embedded tables past 256 words

At `fc19428d3360` and `cc9d42495737`, `native_matcher def refname` (the
expression in [routes.hthr](../../perf/bench/regex/routes.hthr)) was
refused with `unsupported constructor Cons`: its word table is 340
entries, and a list literal past 256 elements is not a `Cons` spine the
table reader could walk. Fixed together with the two limits behind it:
a table past 256 entries is now laid out as pieces of 256, so that no
one certificate declaration evaluates more than one piece, and the bytes
of a program past 4 KiB are stated a prefix at a time
([issue](../../issues/native-matcher-unsupported-cons.md)). `refname_run`
and `refname_scan` (10.4 KB of code each) certify, and
[matchers.hthr](../../examples/owned-native/matchers.hthr) declares
them. The benchmark still measures `refname` on the generic route.

Historically at `cc9d42495737`, two cold attempts hit the CPU cap and four cached attempts
reached the address-space cap. The benchmark uses one kernel worker and
larger generation budgets. These were resource stops, separate from the
one unsupported pattern.

For a second application of reusable, checked byte operations, see
[Git packs and DEFLATE](git-packs.md).
