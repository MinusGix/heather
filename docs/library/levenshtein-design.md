# Levenshtein in Heather

This tracks what was awkward to write, what other programs could reuse and
what the compiler could do for us. Check off an item when its example uses
the result. Link the proof, test or issue that settled it.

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
- [ ] **Keeping proofs in sync with loops.** The proof repeats parts of
  `scan` as `hp`, `hn`, `vp` and `vn`. Try stating one equation for the
  generated `scan::step` in terms of these helpers. A change in the word
  expressions should require updating that equation alone when the bit
  behavior is unchanged. Keep the proof connected to the actual fold.
- [ ] **Minimum-cost witnesses.** [`Least`, `only`, `pay` and `choose`](../../examples/owned-native/levenshtein_optimal.hthr)
  say nothing about bytes. Try them on a second problem such as shortest
  paths before choosing a general API. Preserve the witness as well as
  the lower bound. Keep `Alignment` and its length bound here.

## Where would stronger `rule` support help?

Start with a straight-line fragment computing `zero_extend(byte) < 256`
followed by a branch. Can search prove the comparison true and can replay
prune the branch? Use a limit of 255 and input byte 255 as a negative
control. This separates local reasoning from the problem of getting a
length into a callee.

The [word rules](../../lib/native/function_ir/function_ir_rules.hthr)
already include `within_narrow` and `below_yes`. In the owned pipeline,
[`facts_walked`](../../lib/native/bytes_level/bytes_level_search.hthr)
starts with an empty range map. [`premises_known` and `concluded`](../../lib/native/bytes_level/bytes_level_replay.hthr)
accept only `Is(node)` premises and conclusions for a rule edit.
Adding more range theorems alone leaves that gap open.

- [ ] **Local comparisons.** Compare a direct node rule for the experiment
  with replaying a short derivation of `Within` facts. Favor the latter
  if it also handles the masked index in CRC32 at reasonable cost.
  Check whether a folded comparison reaches the branch as a known bit.
  [`Body::planned`](../../lib/native/bytes_level/bytes_level_search.hthr)
  currently passes on what it learns from the original leaf. Try both a resize
  and an actual byte load. `Known::after` currently clears facts for the
  load destination. Require replay to reject stale facts after a write.
- [ ] **Table bounds across calls.** `scan` accepts short tables and reads
  missing entries as zero. Even `Table` only specifies the observed bits.
  An empty pattern satisfies it with an empty table. Compare specializing
  the fixed-length call inside `distance` with carrying a checked length
  fact into the loop. Preserve the generic entry point's behavior.
- [ ] **Redundant checks in [`stack_fill_u64`](../../lib/lang/ownership/owned_stack.hthr).**
  The loop already tests `i < len`. Trace whether the store guard uses
  the same values or copies. Try reusing the branch fact before adding a
  loop invariant. Check zero-length fills and a loop with a different
  store bound where the guard must stay.
- [ ] **Instruction selection.** The scan materializes all ones and XORs
  twice per byte. [`BitVec::bxor_all_ones`](../../lib/std/bitvec/bitvec.hthr)
  gives the value identity. Try a proved 64-bit NOT lowering and account
  for flags, which NOT preserves and XOR changes. Inspect the generated
  scan for remaining constants, moves and spills.

## How to judge a change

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
