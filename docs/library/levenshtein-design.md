# Levenshtein in Heather

This tracks what was awkward to write, what other programs could reuse and
what the compiler could do for us. Check off an item when its example uses
the result. Link the proof, test or issue that settled it.

> **2026-12-24, on K1.** The files under `examples/owned-native` that this page links are only in the tag `legacy-final-2026-12`. The library has
> [edit_distance.hthr](../../lib/std/text/edit_distance.hthr) (the least number of edits, for lists of anything that can be compared, symmetric, with the triangle inequality) and
> [edit_row.hthr](../../lib/std/text/edit_row.hthr) (one row, proved). So "Split the specification", the symmetry under "Make the fast path easy to call safely" and
> "Prove the row implementation" below are done. Myers' method is still to be rewritten.

## What works today

- [x] [Wagner–Fischer](../../examples/owned-native/levenshtein_spec.hthr)
  defines global unit-cost distance on byte lists of any length.
  [`optimal`](../../examples/owned-native/levenshtein_optimal.hthr) gives
  an alignment at that cost, a lower bound on every alignment and an upper
  bound of the longer input length.
- [x] [Single-word Myers](../../examples/owned-native/levenshtein.hthr)
  implements that distance for patterns of 0–64 bytes and text lengths
  fitting a `u64`. [`distance_optimal`](../../examples/owned-native/levenshtein_proof.hthr)
  checks with zero axioms. The [single-row implementation](../../examples/owned-native/levenshtein_row.hthr)
  has a compilation certificate and differential tests. Its algorithmic
  correctness proof is open.

## What belongs in the library?

The proposed first library release would expose byte distance and its laws.
A small executable example could import them. The mathematical API would
remain useful even on targets without POPCNT.

- [ ] **Split the specification after `levenshtein`.** Move the recurrence
  and alignment theory into `lib/std/text/` in separate modules. Keep
  `Delta`, `rise`, `fall` and the carry proof with Myers. Check that a client
  can use the minimum-cost theorem without importing `owned` or `bv_decide`.
  Document that UTF-8 input counts bytes. Decide whether a second client
  warrants parameterizing the recurrence by element equality.
- [ ] **Make the fast path easy to call safely.** The pattern bound is
  erased at the C boundary. Prove symmetry so either short operand can
  serve as the pattern. For two long operands, decide between a checked
  short-pattern API and a total API with a fallback. The current row also
  has a 64-byte limit. Test both operand orders at lengths 0, 64 and 65.
- [ ] **Package prepared patterns.** Today callers zero 256 words, call
  `masks` and keep the right length alongside the table. Rebuilding into a
  dirty table silently retains old matches. Have preparation establish
  length, bound and `Table` together, then let repeated scans reuse that
  evidence. Test changing patterns, including a shorter second pattern
  with byte zero. Keep the raw entry points available for the benchmark.
- [ ] **Prove the row implementation against the same recurrence.** At
  inner index `i`, entries through `i` hold the new column and entries
  from `i + 1` through `m` hold the previous one. `diagonal` preserves the old
  cell. Reuse the prefix cost bound to justify word arithmetic. A general
  fallback would also need storage beyond the fixed 65 words.

## Reusable proofs and friction

Start with the duplicate bit law. The [library layout](lib-layout-design.md)
puts a fact with its subject, so a bit-vector client should never need to
import a collection just to reason about complement.

- [ ] **Bit observations.** [`inv_at`](../../examples/owned-native/levenshtein_bits.hthr)
  and [`bit_at_complement`](../../lib/std/data/bitset.hthr) prove the same
  law. Share it beside [`BitVec::bit_at_band` and `bit_at_bor`](../../lib/std/bitvec/bitvec.hthr).
  Keep the premise `i < width` because out-of-range reads return false
  even after complement. Then compare `init_at`, `shifted` and `marker`
  with BitSet's `single_bit` laws. Prove the shifted-one spelling agrees
  before consolidating them. Include shifts by the full width.
- [ ] **Prefix popcount.** The [`tally` lemmas](../../examples/owned-native/levenshtein_bits.hthr)
  already work at arbitrary widths. Expose the count of set bits strictly
  below `i`, with zero, successor and full-width laws. This is rank on a
  word. Bridge [`low_mask`](../../lib/std/bitvec/bitvec_shift_nat.hthr)
  and [`count_ones`](../../lib/std/bitvec/bitvec_count.hthr) without
  pulling Myers into either. Keep `telescope` with the packed column proof.
- [ ] **Byte indexing.** [`byte_write` and `start_table`](../../examples/owned-native/levenshtein_proof.hthr)
  repeat the bound on `b.as_u64().toNat()`. The unequal-key case rebuilds
  two bytes from naturals. Try [`resize_toNat`](../../lib/std/bitvec/bitvec_resize.hthr)
  and [`toNat_inj`](../../lib/std/bitvec/bitvec_nat.hthr) first. Keep
  [`nth_put_same` and `nth_put_other`](../../lib/lang/ownership/owned_laws.hthr)
  as the update laws. Compare [CRC32](../../examples/owned-native/crc.hthr)
  before abstracting the whole table. Its index comes from masking a word.
- [ ] **Finite case proofs.** [`local_law`](../../examples/owned-native/levenshtein_spec.hthr)
  spells out 18 reflexive leaves for two valid signed changes and one
  equality bit. Try finite case splitting here. It should eliminate the
  impossible double signs, preserve readable failure cases and keep proof
  checking cheap. The word-wide carry identity already works with `bv_decide`.
- [x] **Keeping proofs in sync with loops.** [`scan_step`](../../examples/owned-native/levenshtein_proof.hthr)
  states one equation for the generated `scan::step` in terms of
  `vp` and `vn`. The proof of the fold uses this equation. Changing
  the polarity of a temporary left the column proofs untouched.
- [ ] **Minimum-cost witnesses.** [`Least`, `only`, `pay` and `choose`](../../examples/owned-native/levenshtein_optimal.hthr)
  say nothing about bytes. Try them on a second problem such as shortest
  paths before choosing a general API. Preserve the witness as well as
  the lower bound. Keep `Alignment` and its length bound here.

## Where would stronger `rule` support help?

- [x] **Local comparisons.** The [owned examples](../../examples/owned-native/README.md#checked-range-propagation)
  and [replay tests](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr)
  cover a resize and a one-byte load. Search proves a byte is below 256
  using `within_narrow`, `within_const` and `below_yes`. Replay checks
  the steps at the branch even when the comparison itself is dead.
  A limit of 255 leaves the fallback reachable. Replay also rejects a
  stale bound after reassignment or a join with the opposite edge.
  See [the scoped proof API](../native/optimizer-design.md#122-asking-for-a-local-fact).
- [x] **Masked values in CRC32.** The [CRC32 example](../../examples/owned-native/crc.hthr)
  used 18 range-dependent rewrites with local propagation, shrinking
  certified code from 898 to 820 bytes. Loop induction cuts it to 810.
  Besides pruning the extra fill guard, the optimizer now knows that
  `crc_table` carries a fixed limit of 256. In the loop body `i < 256`
  lets `narrow_back` remove the trip through 32 bits. This is the 19th
  range-dependent rewrite.
- [x] **Redundant checks in [stack_fill_u64](../../lib/lang/ownership/owned_stack.hthr).**
  The saved length and slice length are separate loop parameters. The
  [induction proof](../native/optimizer-design.md#123-loop-invariants-and-call-arguments)
  follows the copy on the backedge. The store guard disappears, bringing
  certified `distance` from 634 to 627 bytes. Zero trips, unequal limits
  and an initially equal but changing bound have regression tests.
- [x] **Bulk initialization.** The [verified fill lowering](../native/optimizer-design.md#124-lowering-a-counted-fill)
  selects `rep stosq` for both the masks and the 65-word DP row, and
  `rep stosd` for CRC32. Certified code shrinks from 627 to 603 bytes
  for `distance` and from 810 to 785 for `crc32`. The
  [loop refinement](../native/optimizer-design.md#125-proving-one-loop-pass-in-heather)
  handles renamed locals and either capture order for the value and
  length. Alternate input registers and unrolled loops remain open.
- [x] **Fuse the lookup and update guards in `masks`.** A [registered loop pass](../native/optimizer-design.md#126-registered-loop-passes)
  proves that both comparisons pick the same arm, even with a short
  table. This cuts certified `masks` from 96 to 88 bytes and `distance`
  from 603 to 595. [Setup is faster](../archive/native-benchmarking.md#fusing-the-mask-table-guards).
  Compiler work increased on a match. Try sharing the facts used for
  fusion with word replay, and tracking liveness per arm so the unused
  OR in the out-of-range arm also disappears.
- [x] **Specialize a single call.** The [IR example](../../examples/owned-native/levenshtein_specialize.hthr)
  proves the lookup fallback in `scan` can go under a caller hypothesis
  of 256 words. A 255-word table keeps the fallback.
- [ ] **Use the specialization inside `distance`.** [Track the length](../native/optimizer-design.md#from-a-local-certificate-to-a-specialized-call)
  supplied by the shim and prove dispatch. A single length test before
  the loop could supply the hypothesis while keeping a fallback.
  Keep standalone `scan` valid for short tables. Even `Table` only
  specifies the observed bits. An empty pattern satisfies it with an
  empty table. The scan still checks each lookup.
- [x] **Version the builder.** A length test at entry lets the 256-word
  arm remove the table check inside the loop. The generic arm still
  supports other lengths. Both schemas share one replay of the builder.
- [x] **Instruction selection.** The [scan](../archive/native-benchmarking.md#reading-the-generated-assembly)
  now uses indexed word loads and NOT. Both arms of `masks` now use
  [indexed OR](../archive/native-benchmarking.md#checked-loop-versioning-and-indexed-or).
  The two changes together cut 64 × 64 time by 6% on the reference CPU.
- [x] **Remove leftover setup instructions.** Local liveness and keeping
  the loop-carried copy remove [two immediate moves](../archive/native-benchmarking.md#eliminating-the-two-constant-moves)
  per pattern byte. This took the fast loop from ten instructions to eight.
- [x] **Fold the byte address into MOVZX.** [Indexed byte loads](../archive/native-benchmarking.md#indexed-byte-loads)
  remove one LEA per input byte in both builder arms and the scan.
  This took the fast builder loop to seven instructions over 23 bytes.
- [x] **Rotate the loop.** [Verified lowering](../native/optimizer-design.md#loop-rotation)
  jumps to the test on entry and uses a backward conditional branch.
  The fast builder now repeats six instructions over 21 bytes. The
  [timings](../archive/native-benchmarking.md#loop-rotation) depend on alignment.
- [x] **Shorter recurrence.** Two [standard rules](../../lib/native/function_ir/function_ir_rules.hthr)
  bypass a masked XOR and recover incoming carries from an addition.
  Both apply to `scan` and to the loop in `distance`. The
  [measurements](../archive/native-benchmarking.md#shortening-the-levenshtein-recurrence)
  separate the source change from each rewrite and track replay cost.
- [x] **Choose a mask's polarity across uses.** The [word pass](../native/optimizer-design.md#choosing-a-mask-or-its-complement)
  recovers the fast loop from the direct equations. Both schemas share
  the pass and replay proof. The source-level `scan_step` now takes `refl`.
- [ ] **Recognize more schedules.** The current templates require adjacent
  nodes in a fixed order. Try matching across independent instructions
  and estimating the cost of an extra live word before taking a match.
  Keep the checks for escaping scratch values and incompatible widths.

## How to judge a change

Run [`scripts/bench-native --kernels`](../archive/native-benchmarking.md#levenshtein-and-crc32)
to compare the two optimizer settings, C Myers and the row algorithms.
The empty cases measure setup. Compare the one-pattern runs with C's
generic and fixed-length lookups to guide specialization work.

Use the [build and benchmark recipe](../../examples/owned-native/README.md#levenshtein-distance)
and [native integration test](../../crates/cli/tests/native_dropin.rs).
Short independent pairs expose setup costs. Reusing one pattern across
128 texts isolates the scan. Long texts give the inner loop more weight.
Keep the independent C reference and the zero-axiom check.

Measure optimizer work separately with `scripts/perf ab` and
`scripts/timings`. The [fixed-point change](../../issues/bytes-level-passes.md)
already reduced evaluator steps while preserving the plan
([`stop_preserves_plan`](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr)).
For a new optimization, record which guard or instruction disappeared,
the effect on runtime and the cost of finding and checking the edit.
