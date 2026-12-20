# Wave 7 · words, lists and folds

At `c080a820e`, these 18 new source slices bring the running count from
73 to **91 distinct library sources** under the Wave 6 counting convention.
They contain 454 lines, 112 source declarations (excluding imports and
directives) and 71 theorems. The K1 ports cover the operations and laws
listed below. They do not certify the entire original files.

`entry.hthr` reaches all 18 plus `support.hthr` and itself. The integration
test follows production discovery order, rejects source axioms and proof
holes, elaborates each file with elab-v2-arena, exports the declarations
and independently checks the complete wire stream with `k1::wire::replay`.
It checks for axioms again in the exported declarations and replayed globals.
The entry stream has 197 declaration roots, 208 global slots and 129473 bytes.
The second test input `termination.hthr` shares three of these files and adds
measured implementations. Its stream has 100 roots and 108 slots. Both
streams passed with zero axioms, zero `sorry` and zero `defer()` calls.

## Source map

Paths are relative to `lib/std/`. Append `.hthr` to each path. Each port
keeps the original basename. Word operations use least-significant-bit-first
Boolean lists with explicit width where needed. The counter in `run_up`
and the ASCII codes in `byte` use Nat, so these slices do not model overflow.

| Source | Checked slice |
|---|---|
| algebra/big_operator | Nat range sum and pointwise congruence by induction |
| algebra/finite_fold | Nat sum over an explicit enumeration, transported through map congruence |
| bitvec/bitvec_bits | Zero-default lookup, one-hot construction and lookup at any in-range position expressed with extra width |
| bitvec/bitvec_bounds | Modulus, unsigned fit predicate, byte modulus and a chained bound |
| bitvec/bitvec_concat | Repeated doubling for the high part of a concatenation and its step equation |
| bitvec/bitvec_count | Trailing zeros, population count and the general width bound |
| bitvec/bitvec_loop | Generic state iteration with ascending counter and step law |
| bitvec/bitvec_resize | Zero extension, truncation and proof of output length |
| bitvec/bitvec_shift_nat | Logical right shift by dropping low bits, value equations and index shift |
| bitvec/bitvec_signed | Digit bound and complement sum for arbitrary widths |
| bitvec/byte | ASCII decimal, case and alphanumeric predicates with boundary checks |
| data/array_dense | Alternating traversal and equality with even-index reads for any fallback |
| data/bitset | Word OR at head and tail, mask insertion and a linked difference method for clearing a bit |
| data/list_pointwise | Polymorphic map extensionality and identity |
| data/swiss_table | Separate group and lane injectivity proofs for eight-lane slots |
| data/trail_array | Undoing a push by dropping the last element for every list |
| data/vector | Indexed snoc, reversal, entries and proof of entries length |
| data/xor_filter | One-bit XOR cancellation and back-substitution for the first slot |

The entry uses the imported `Difference(Bool)` instance through
`designation - := Difference::minus;`. The benchmark checks that the entry
recorded this class read. The entry also exercises inline `simp()`, `omega()`
and a two-step `calc`. The Swiss table proof uses `apply(next_larger)` with
the index inferred from the goal. The separate termination file uses
`measured_eq` to prove by induction that the `decreases` version agrees
with structural doubling for every input. The `while … decreasing` version
is checked at zero and three iterations for arbitrary starting values,
including agreement with `run_up` at three.

## Reproduction

From the workspace root, run

```sh
cargo test -p heather-k1-corpus --test wave7
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo build --release -p heather-k1-cli
target/release/heather-k1 check crates/k1-corpus/wave7/entry.hthr
target/release/heather-k1 check crates/k1-corpus/wave7/termination.hthr
cargo test --release -p heather-k1-corpus --test wave7 -- --ignored --nocapture
```

The CLI checks both inputs directly. It has no cache flag at this base.
The ignored test uses Bash to link a separate Rust driver against the
workspace's release `heather-k1-modules` and `heather-k1` artifacts without
changing the corpus manifest. Compilation and source copying are untimed.

## Release results

AMD EPYC 9V74 80-Core Processor, Linux x86-64, four CPU equivalents by
cgroup quota, rustc 1.100.1 (20ddd0171 2026-11-25). One complete warmup
round was discarded. Each column reports the median of five further
rounds. Each round starts with a fresh temporary source copy and empty
segment cache. OS page caches were left alone. Build phases run in order
in one process, calling `build_file` anew each time. Wall time includes
discovery, cache lookup and any elaboration and writes. Both project
verifiers and sidecar round trips run after each timer stops. Rebuilds
come from `Build.checked`. Throughput uses the 197 entry wire roots,
including generated helpers. Sizes sum file lengths immediately after cold.

| Phase | Wall ms | Rebuilt | Decls/s | .k1s bytes | .k1r bytes | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| Cold | 377.207 | 20 | 522.3 | 244039 | 243 | — |
| Warm | 6.881 | 0 | — | — | — | — |
| Opaque proof edit | 6.279 | 1 | — | — | — | — |
| Unrelated register edit | 6.449 | 1 | — | — | — | — |
| Independent replay | 61.380 | — | — | — | — | 2964 |

The opaque edit replaces `apply(doubled_succ, x, 0)` with `Refl()` in
`doubled_once`. Its proof hash changes and the module interface stays
identical. The direct consumer `modulus_one` in `bitvec_bounds` remains
cached. Keeping that edit, the next phase adds `register grind doubled_once;`
beside `register simp doubled_succ;`. The recorded delta grows from one to
two entries. Both phases rebuilt only `bitvec_concat` in every round.
This demonstrates cutoff for an unused registration. It does not measure
invalidation of a client that queries the edited entry.

Replay uses the original entry wire in a fresh child per round. Only
`wire::replay` is timed, excluding process startup and reading the bytes.
Peak RSS is the child's Linux `VmHWM` including its input buffer.

## Wave 8 friction

- Passing `termination.hthr` to `build_file` fails with `unexpected helper`.
  Isolated measured recursion and decreasing loops both reproduced it.
  Segment layout currently recognizes omega and order helper blocks. The
  measured definitions also generate accessibility machinery and equations.
  Keep the 20-file entry closure intact for all cache measurements. The
  supplemental termination file is checked and replayed separately.
- An imported expression-position `calc` in `fits_under` led to
  `import width` and, with order helpers already installed, `import changed
  during replay`. Using `by calc` there works. Import signature replay
  looks for a `by` token before retaining arithmetic theorem bodies.
  Test expression-triggered installations across imports in Wave 8.
- A nested `omega()` inside a calc step reported that it requires an
  expected type. A standalone typed arithmetic lemma works. Likewise
  `simp(ih(...))` did not unfold the resize goal. An explicit successor
  congruence lemma with `rw` handles that induction step.
- Structural recursion on the tail of a tail in `array_alternate` reported
  `expected recursive child`. A Boolean keep/skip state makes the recursive
  call structurally immediate and preserves the even-index read law.
- The formatter canonicalizes `while n > 0 decreasing n` to
  `while n > 0 decreases n`. The test keeps the requested input spelling
  and accounts for this one change when checking formatted output.
