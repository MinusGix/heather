# Wave 7 · words, lists and folds

At `c080a820e`, these 18 new source slices bring the running count from
73 to **91 distinct library sources** under the Wave 6 counting convention.
They contain 454 lines, 112 source declarations (excluding imports and
directives) and 71 theorems. The K1 ports cover the operations and laws
listed below. They do not certify the entire original files.

`entry.hthr` reaches all 18 plus support, termination and itself. The integration
test follows production discovery order, rejects source axioms and proof
holes, elaborates each file with elab-v2-arena, exports the declarations
and independently checks the complete wire stream with `k1::wire::replay`.
It checks for axioms again in the exported declarations and replayed globals.
The entry stream has 213 declaration roots, 226 global slots and 150464 bytes.
The test also checks `termination.hthr` alone with its imports. Its stream has 100 roots and 108 slots. Both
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
`designation - := Difference::minus;`. The entry also exercises inline `simp()`, `omega()`
and a two-step `calc`. The Swiss table proof uses `apply(next_larger)` with
the index inferred from the goal. The imported termination file uses
`measured_eq` to prove by induction that the `decreases` version agrees
with structural doubling for every input. A version that keeps the result in an argument
is checked at zero and three iterations for arbitrary starting values,
including agreement with `run_up` at three.

## Reproduction

From the workspace root, run

```sh
scripts/test -p heather-k1-corpus --test wave7
```

`scripts/perf` measures how long checking takes (perf/README.md).

## Wave 8 friction

- Resolved at `1b21106d6`. The earlier `unexpected helper` failure no
  longer prevents caching the measured equation and decreasing loop.
  Both are now in the entry closure and also replayed in isolation.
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
- `while` and `for` need `std::core::loop`, which these files don't import.
  `crates/k1-cli/tests/loops.hthr` tests them.
