# From byte operations to a Git pack inspector

**Proposed first Git tool** — Given a self-contained pack, list each
object's offset, type, reconstructed size and ID, or explain why inspection
stopped. A mirror, archive or import service could check downloaded objects
before trusting them. A correct ID establishes a relationship to the bytes.
Authenticity still requires a trusted expected ID or other provenance.

The smallest independent deliverable is the **delta interpreter**. It can
use an existing inflater. It exercises bounded parsing, checked arithmetic
and byte copying and gives a real customer for those operations before a
complete codec exists. The [matcher project](regex-benchmarks.md) can ship
independently.

## Measure the actual work

Use a full Heather checkout with history through `cc9d42495737`, Linux
x86-64, Git, Python 3, the project's Rust toolchain, a GNU-compatible C++17
compiler, zlib and libdeflate development packages. From the repository root
run

```sh
cargo build --locked -p heather-cli --bin heather
scripts/bench-pack > target/pack.csv
```

[The script](../../scripts/bench-pack) accepts optional `CPU` affinity,
`CXX`, `HEATHER` and `LIBDEFLATE_LIBS`. It certifies the three Heather
[CRC functions](../../examples/owned-native/crc.hthr), then generates both
workloads. Corpus counts go to stderr. The CSV reports one invocation over
all streams, median and second-lowest/highest ns in nine warmed batches and
decimal MB/s. For fixed sizes, seeds and optimizer modes also run
[`scripts/bench-native --kernels`](../archive/native-benchmarking.md#levenshtein-and-crc32).
That harness already compares building and reusing the table.

[The corpus generator](../../perf/bench/pack/corpus.py) sends the blob IDs
and paths of `lib/**/*.hthr` to `git pack-objects` in a single thread, with
offset deltas and object and delta reuse disabled. It reads only these
locally generated packs. It checks the SHA-1 trailer, inflates the streams,
applies each delta and checks every reconstructed blob ID against Git's
object list. It writes a pair of little-endian 32-bit sizes followed by
the zlib stream for each entry under `target/bench-pack/`. These Python
assertions and the C++ record reader are benchmark tools for trusted local
data. Keep them out of the product.

The snapshot uses one tree. History uses `git rev-list --objects -n 512`
restricted to `lib`. Record Git version and counts since packing decisions
can vary. With Git 2.56.1 on the pinned input the two workloads were

| Quantity | Snapshot | History |
|---|---:|---:|
| Objects | 1,797 | 3,828 |
| Compressed stream bytes | 10,721,604 | 11,820,194 |
| Inflated bytes including delta instructions | 56,682,092 | 61,334,250 |
| Deltas / maximum chain depth | 22 / 3 | 1,964 / 22 |
| Inflated delta instructions, bytes | 995,699 | 1,371,159 |
| Bytes copied from bases | 1,913,584 | 153,895,183 |
| Bytes inserted by deltas | 663,372 | 777,683 |
| Reconstructed blob bytes | 58,263,349 | 214,635,957 |

The history workload turns 1.37 MB of instructions into 154.67 MB of
delta results. Cap the total reconstructed bytes, retained bases, chain
depth and repeated work separately from the compressed and inflated sizes.
A per-stream output limit alone leaves most of that work unaccounted for.

### Separate CRC, inflate and copy timings

The [driver](../../perf/bench/pack/bench.cpp) checks every CRC against zlib
and every decompressed byte between zlib and libdeflate before timing.
`rebuild` calls Heather's seeded CRC-32/ISO-HDLC with seed zero once per
stream. `reuse` calls the same update with an already built table, preserving
both inversions. The checksum covers the **compressed zlib stream only**.
The Git index's entry CRC also covers the entry header and base reference.
The zlib wrapper itself uses Adler-32. The Git object ID and pack trailer
are separate hashes.

The two inflate rows time existing libraries on preallocated buffers.
zlib uses `uncompress` for each object. libdeflate reuses a decompressor.
Throughput counts expanded bytes for inflate and compressed bytes for CRC.
No Heather inflater has been timed.

### What reusing the table buys

On `fc19428d3360` with these benchmark files, EPYC 9V74 VM, vCPU 3, GCC
14.2 `-O3 -march=native`, zlib 1.3.1 and libdeflate 1.23, the medians of
[three repeat runs](../../perf/bench/pack/epyc.csv) of the built driver
were as follows. Each cell is ms
for one pass over that corpus. Compare within rows.

| Workload | Heather rebuild | Heather reuse | zlib | libdeflate |
|---|---:|---:|---:|---:|
| Snapshot CRC | 28.78 | 25.66 | 3.99 | 0.269 |
| History CRC | 35.29 | 28.92 | 5.19 | 0.365 |
| Snapshot inflate | — | — | 146.05 | 46.13 |
| History inflate | — | — | 161.24 | 52.50 |

Reusing the table cut elapsed time by about 11% and 18% respectively.
The savings per stream were similar, roughly 1.7 microseconds. History
has more short streams. Even after that saving, zlib's CRC took about
one sixth of the time. Prioritize the update loop for the next experiment.
Absolute timings vary on this VM. For example, snapshot zlib CRC ranged
from 3.00 to 4.50 ms across the three runs.

A separate exploratory DEFLATE token trace at `cc9d42495737` contained 3,605,426 copies.
73.3% were shorter than 16 bytes and 99.0% were disjoint. Replaying it
took 88.4 ms with a bytewise Heather copy, 62.0 ms with a C++ forward loop
and 42.0 ms with C++ fill for distance one, bulk copy for disjoint ranges
and forward copying otherwise. The outer loop and literal writes were C++
in all three. This included trace traffic and a call per copy. It provides
a reason to study inlining and short copies. A fused decoder has different
costs. The current script reproduces the corpus, CRC and inflate comparisons
only. Do not add replay times to decoder times.

## What belongs in Heather

Prove each operation once against a simple reference. Keep the specialized
choice of representation or algorithm behind the same interface. Require a
second concrete use and a performance comparison before generalizing.

| Operation | Contract to reuse | First consumers |
|---|---|---|
| Bounded byte cursor | Success returns a value and exact untouched suffix. Failure leaves a defined cursor position. | Pack headers, delta fields, zlib framing |
| Slice copy and fill | Checked ranges, unchanged frame, exact destination bytes | Delta insertion, base slices, stored blocks, distance-one repeats |
| Evolving-history copy | Each byte reads the output prefix already produced. Overlap can repeat a short sequence. | DEFLATE backreferences |
| Incremental digest | Updating on two slices agrees with their concatenation, including empty slices | Git index CRC, gzip CRC, object hashes with separate algorithms |
| Offset map and bounded base cache | Exact lookup and reconstruction preserved across insertion, eviction and reloading | Pack offsets, delta chains, later index building |

Git copy instructions read an **immutable base**. For DEFLATE, copying
six bytes at distance two after `ab` produces `ababab` from the evolving
output. A snapshot-style `memmove` is insufficient in that case. Share
the disjoint-range lemma, then prove the overlapping algorithm separately.

### First implementation sequence

1. Specify a delta program as inserts and base slices. Validate base and
   result sizes, varint overflow, the byte-presence mask, reserved opcode
   zero, copy length zero meaning 65,536 and exact instruction consumption.
   Prove success yields the specified bytes inside the caller's buffer.
   Also prove acceptance of supported valid inputs within budget. Test
   sparse offset fields, boundary lengths, truncation and trailing garbage.
2. Read pack v2 SHA-1 blobs and earlier-base OFS_DELTA entries. The offset
   distance encoding differs from delta size varints. Require exact entry
   boundaries and a valid pack trailer. Hash the reconstructed object with
   its Git header, e.g. `blob ` followed by decimal size, NUL, then payload.
   Initially state assumptions for the inflater and hash routines. Keep
   unsupported forms and resource exhaustion distinct from malformed input.
   Add ordinary trees, commits and tags before claiming general repository
   support. Defer REF_DELTA, thin packs, SHA-256 repositories and checkout.
3. Publish a C-callable reader and a read-only inspector. Cross-check every
   object, including the base chain, using a pinned Git binary in a scratch
   object store. Compare `git index-pack`, `git verify-pack -v` and
   `git cat-file --batch` against the same input. Include both workloads
   and fixed small negative examples. Measure complete inspection time,
   peak retained bytes and cumulative copy work.
4. Replace the external inflater when it advances the application. A
   [Git pack](https://git-scm.com/docs/gitformat-pack) contains adjacent
   zlib streams. Return the **exact consumed prefix**, leave subsequent
   bytes untouched and check Adler-32. Prove that input and output splits
   across bit fields, code tables, backreferences and trailers preserve
   results. Distinguish need-input, need-output, invalid and done.

### Performance and proof references

* For CRC, quantify reuse first. If the long-stream gap persists, try a
  proved multi-byte update or polynomial folding with feature dispatch.
  The x86 CRC32 instruction uses CRC-32C, a different polynomial.
* For [DEFLATE](https://www.rfc-editor.org/rfc/rfc1951), first prove a
  reference bit reader and canonical Huffman decoder. Refine to wide refills
  with safe tails, packed lookup entries that consume exactly the reference
  bits and inlined short copies. Budget the 32 KiB history separately. For
  compression, allow a heuristic to propose matches and check them against
  the input. Track ratio alongside encode speed.
* [Senjak and Hofmann](https://github.com/kim-em/lean-zip/blob/11c1557c86fb449ddd2f1963e888327f8115393b/references/codings.tex)
  and [CakeML](https://github.com/CakeML/cakeml/blob/7babc3d091ea644e651f0b3835c7a2d336ac306c/examples/deflate/deflateScript.sml)
  are useful precedents for round trips. Require format conformance
  separately. [lean-zip's production theorem](https://github.com/kim-em/lean-zip/blob/11c1557c86fb449ddd2f1963e888327f8115393b/Zip/Spec/InflateProductionCorrect.lean)
  relates bounded decoding to an independent bitstream relation allowing a
  suffix. Account for native primitives when comparing trust assumptions.
* [Rattle's zlib](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib)
  checks three variants against a reference decoder. Its top-level zlib
  format rejects dictionaries and trailing bytes. The raw decoder exposes
  consumed input. Its [published benchmarks](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/benchmark/README.md)
  report 1.51–1.56× libdeflate 1.26 for the faster variants on warm
  held-out files, 1.01× on warm 4 KiB pieces and 0.35–0.36× on fresh 4 KiB
  runs. Those are upstream results on a different host. Benchmark repeated
  small objects in one process before choosing a Git strategy.

## How close to Git can we claim to be?

Write the public format relation first. The initial theorem should relate
accepted bytes to a sequence of objects and an exact final offset under
stated bounds. Restrict any compatibility claim to the supported inputs.
A stricter resource policy can deliberately reject packs Git will read.

For **differential testing**, pin the Git executable hash and build, platform,
arguments, object format, config, locale and initial store. Normalize
observable results such as success class, object IDs, types, bytes, offsets
and stored objects. List exclusions such as timing, progress text and
temporary filenames. A matching test corpus is empirical evidence.

For **binary equivalence**, a separate theorem must connect a particular
Git executable to those observations on the same domain. Specify the loader,
external libraries, system calls, filesystem and resource assumptions.
Prove each implementation refines a common deterministic specification, or
relate their executions directly. Start with one bounded routine. A proof
about Heather and a collection of Git outputs cannot establish that result.

### Licensing and provenance

One option is an independently written, reusable core under Heather's
[existing license choices](../../Cargo.toml), with a separate GPL-compatible
Git integration that can be distributed under the applicable Git terms.
Use public format documents and independently authored fixtures for the
core. Record sources, licenses, versions and what was copied for any reused
code, tests, data or generated artifacts. Keep adaptations of Git source
out of the permissive core unless their licensing permits inclusion.

Running an installed Git as a comparison oracle is a different activity
from redistributing its code or binary. A wrapper or repository boundary
alone does not settle the combined work's obligations. Review
[Git's COPYING](https://github.com/git/git/blob/2b8f67cf026274450a444a363100d33b45040298/COPYING),
per-file terms, linked dependencies, source distribution and notices before
shipping. Check any proposal to embed Git machine bytes in a proof artifact
separately. This is a design option pending licensing review.
