# Wave 10 · words, numeric representations and execution

Wave 10 adds **30 distinct lib/std sources** to the 137 in Waves 1–9,
for **167 cumulative sources**. As in Wave 9, a port covers the listed
slice of a library file. Support and entry count only toward closure
statistics. The harness checks each original path, searches earlier
waves for bare and directory-qualified filenames, and compares the
discovered closure and per-file theorem counts with the manifest.

The 32 Heather files contain **601 lines, 176 source declarations and
109 theorems**. Counts exclude imports, registrations, linked designations
and generation directives from declarations. Arena elaboration yields
254 exported roots and 297 globals. The independent replay of the
143778-byte wire stream checks all 297 globals. The harness rejects
axioms in source, exports and replay, plus `sorry` and `defer(` in
source. Only generation placeholders skip the syntax axiom check.

## Source map

Each path is relative to `lib/std/` and omits `.hthr`. Each port keeps
the original basename.

| Source | Checked slice |
|---|---|
| algebra/ordered_sign | Positivity of successor and preservation under Nat addition |
| arch/x86_64/x86_64_layout | End address from instruction lengths, instantiated with a stack load |
| arch/x86_64/x86_64_relative_bounds | Both directions of the displacement bound given the decoded gap, including the rel8 backward limit |
| arch/x86_64/x86_64_stack | Five-byte disp8 load/store shape with supplied REX and ModRM, fixed SIB and computed opcode |
| bitvec/bitvec_bytes | Big-endian conversion and round trip for two Nat byte slots without range constraints |
| bitvec/bitvec_nat | One-bit conversion and AND upper bound |
| bitvec/bitvec_order | Unsigned reflexivity, transitivity and masking at width one |
| bitvec/bitvec_zero_mask | One-bit complement sum, all-ones identity and zero detection |
| data/backtrack_union_find | Oriented edge endpoints and reversal of a proof step |
| data/egraph_history | Extraction view clears pending work, preserves edge log and node count, and is idempotent |
| data/patricia_bits | Equality on already masked prefixes and zero test on an extracted branch bit |
| data/patricia_map | Branch lookup with precomputed child results, covering miss, left and right |
| itree/coitree | Observation and reconstruction of finite return and silent-step trees |
| itree/coitree_lag | Finite leading silent delay, reflexivity and right extension |
| itree/itree_deep | Cut depth on a silent chain represented by its length, weakening and step |
| locale/formal_topology | Principal opens on Nat, downward closure and generator monotonicity |
| locale/frame | Boolean meet associativity, idempotence and top identity |
| machine/part | Offset and size of nested parts with containment arithmetic |
| machine/part_path | Translation of separated spans, path fit and nested addressing |
| machine/vector_path | Entry updates on list representations preserve length at every index |
| num/bounded_int | Unsigned one-bit embedding, round trip and bound |
| num/float/dyadic | Nonnegative mantissa and exponent, doubling and rational interpretation |
| num/float/interval | Strict separation for whole and bounded intervals with integral dyadic points |
| num/float/summation | Absolute sum on exact integer inputs, nonnegativity and head bound |
| num/int | Signed constructors, involutive negation and negative-to-Nat clamping |
| num/rat | Cross multiplication on nonnegative fractions with successor denominators, including 1/2 and 2/4 |
| os/linux/linux_calls | Successful write prefix and failed write, with full-write induction |
| os/linux/linux_world | Newest-first history of descriptor and write response under a history-dependent strategy |
| text/regex/dfa | Nat-state run and complement for arbitrary words by induction |
| text/regex/matcher | Best-position update on acceptance and rejection with unbounded Nat counters |

## Entry and cache coverage

Entry resolves `*` through the imported Multiply designation for Boolean
meet. It calls `simp()` with the imported dyadic simp rule, uses
`by calc` for doubling, and checks `omega()` and `apply(...)` in term
position. The stack opcode uses generated decidable equality and the byte
round trip uses generated extensionality.

The measured recursive stride advances by a five-byte instruction.
Induction via its generated equation proves agreement with repeated
layout for every count. A separate `while m > 0 decreasing m` loop
agrees with two instructions for arbitrary initial addresses via a
`calc` expression. The loop itself has no general invariant proof here.

## Release measurements

Run from the repository root with Bash and Rust.

```sh
cargo test -p heather-k1-corpus --test wave10
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test wave10 wave10_bench -- --ignored --nocapture --test-threads=1
```

Base `e6d198cbe`, Linux x86-64, Intel Xeon Platinum 8573C, four CPU
equivalents by quota, rustc 1.100.1 (20ddd0171 2026-11-25). One full
warmup was discarded. Values are independent column medians of five
rounds on a shared host. Each round copies the sources to a new
directory with an empty module cache. OS caches remain intact.

| Phase | Wall ms | Rebuilt | .k1s bytes | .k1r bytes | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Cold | 1489.084267 | 32 | 284123 | 478 | — |
| Warm | 27.386733 | 0 | — | — | — |
| Opaque proof edit | 63.981578 | 1 | — | — | — |
| Unrelated register edit | 81.589351 | 1 | — | — | — |
| Independent replay | 188.037062 | — | — | — | 3124 |

Cold file lengths total **284601 bytes**. Only `build_file` is timed
for the cache phases. Both kernels verify each build and all registry
sidecars reload outside the timer. A fresh child reads the original
entry wire and times only `k1::wire::replay`. Linux VmHWM includes
the input buffer. The maximum measured replay peak was 3212 KiB.

The first edit replaces `apply(scale_step, 0)` in `dyadic.scale_once`
with `Refl()`. Only dyadic rebuilds. Its proof hash changes while
the interface stays fixed, even though entry uses the proof. Appending
`register grind scale_once;` next grows the registry from one entry to
two with the same proof hash. Again only dyadic rebuilds. An untimed
warm reload checks both the updated registry and proof hash with zero
rebuilds. The harness also checks the Multiply class read in entry.
Invalidation of a queried grind rule remains unmeasured.

## Wave 11 friction

- Omega rejected the Boolean case goal containing `bit_nat(band(x, y))`
  as unsupported linear arithmetic. Supplying Nat inequalities from
  support at each constructor worked. Try reducing these wrappers before
  arithmetic reification.
- The kernel rejected reflexivity for 1/2 versus 2/4 with infix
  multiplication. Explicit multiplication by Nat recursion made this
  closed check compute. The underlying conversion issue is still open.
- Applying the generic backward bound at 127 reported `depth`, even
  with `127 + 1` in the target. Direct `omega()` proved the concrete
  bound with 128. Compare conversion costs for the two proofs.
- A bare `Refl()` in the walk calculation reported an arity error.
  In the doubling calculation `by rw(scale_once)` needed an expected
  type. A named equality and explicit transport respectively worked.
  The formatter still prints loop `decreasing` as `decreases`.
