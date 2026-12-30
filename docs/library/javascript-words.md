# When does converting a BigInt to Number lose a byte?

```js
const x = 9007199254740749n
const y = x + 256n

BigInt.asUintN(8, x)           // 13n
BigInt.asUintN(8, y)           // 13n
Uint8Array.of(Number(x))[0]    // 13
Uint8Array.of(Number(y))[0]    // 12
BigInt(Number(y))              // 9007199254741004n
```

The first input is the largest Number that gives the byte 13. Adding
one byte modulus takes us to a tie between two representable integers.
Rounding to nearest with ties to even picks the lower one here.

## What survives conversion?

For every BigInt z, compare the following two routes to a word of
width w. The formal result covers both signs and every width from
zero through 53. The six [Number operations](../../examples/javascript/number_width.hthr)
in ECMA-262 use 8, 16 and 32.

1. Apply `BigInt.asIntN` or `BigInt.asUintN` directly.
2. Call `Number(z)`, apply the corresponding integer conversion and
   convert the integral result back to BigInt.

[`Calls::same_route`](../../examples/javascript/number_discrepancy.hthr)
proves that the results agree **exactly when z is representable in
binary64 or z is a multiple of 2ʷ**. The statement includes the final
state of the calls. The explicit `Number` matters. Passing a BigInt to
`ToNumber` directly throws.

The second alternative can hide an enormous error. For example, both
routes give zero on `1n << 1024n`. The Number route goes through infinity.
Adding one to that BigInt changes only the direct route.

To see why there are no other cases, write d for the bit length of
|z| minus 53, floored at zero. [`rounded_bits`](../../examples/javascript/number_rounding_grid.hthr)
uses monotonicity and the spacing of binary64 to prove that the rounded
value has zeroes in the low min(d, w) positions after conversion. This
also holds if rounding carries into the next power of two. When d is
smaller than w, these are precisely the bits that had to be zero for
[exact conversion](../../examples/javascript/bigint_grid.hthr).
When d reaches w the entire observed word is zero. [`prefix`](../../examples/javascript/number_agreement.hthr)
gives the resulting divisibility test. Its mathematical word comparison
works through width 971. The proof about the Number result uses the
smaller bound so that every unsigned word itself fits in binary64.

## Which residues remain possible?

Let f be a finite Number with magnitude at least 2^(52 + k).
For 0 ≤ k ≤ w ≤ 52, the possible unsigned w-bit results are **all**
the multiples of 2ᵏ in [0, 2ʷ). This is an equality of sets.
[`spectrum`](../../examples/javascript/number_boundary.hthr) constructs
an input for every allowed r by adding r to 2^(52 + k).
For necessity, [`lattice`](../../examples/javascript/number_vanishing.hthr)
shows that f is an integer multiple of 2ᵏ, on both sides of zero.

| Width | Only even residues from magnitude | Only zero from magnitude |
| --- | --- | --- |
| 8 | 2⁵³ | 2⁶⁰ |
| 16 | 2⁵³ | 2⁶⁸ |
| 32 | 2⁵³ | 2⁸⁴ |

The last column holds for both signed and unsigned conversions.
Both infinities, NaN and either signed zero also give positive zero.

## What is the last input for a given word?

For a nonzero unsigned residue r let k be its number of trailing
zero bits. Then the **greatest finite Number** giving r is

```text
2^(53 + k) − 2^w + r
```

[`greatest_input`](../../examples/javascript/number_gaps.hthr) computes k
from the bits of r. The [witness](../../examples/javascript/number_last_residue.hthr)
is exactly representable. A larger input with the same residue would
have to lie at least one full period ahead. That would put it in a
region where the low k + 1 bits must all be zero. The [upper bound](../../examples/javascript/number_last_laws.hthr)
uses the first set bit of r to rule that out.

For example, a byte can still read 128 at 2⁶⁰ − 128. Its low seven bits
are zero. At that magnitude no other nonzero byte is possible.
For the byte 12 the last input is 2⁵⁵ − 244. One period later the Number
route gives 16, so the change can go in either direction.

## How do calls compose?

Each [released algorithm](../../examples/javascript/number_width.hthr)
calls `ToNumber` once and propagates an exception. It returns positive
zero for either signed zero or a nonfinite input. Otherwise it truncates
toward zero and takes a Euclidean remainder. A signed read subtracts the
modulus when the high bit is set. The [ecmarkup reader](../../scripts/ecma-import/number_width.py)
checks the guard before projecting to a real number, follows the local
bindings and checks the sign threshold against the actual modulus.
The [second translation](../../scripts/ecma-import/number_width_tree.py)
reads ESMeta's JSON, including the signs of all three zero literals.
It selects a signed or unsigned `BitVec` read. [`converted`](../../examples/javascript/number_width_laws.hthr)
compares the two results, including the state after a failed coercion.

The [seven claims](../../examples/javascript/number_width_notes.hthr)
in the release notes cover idempotence, opposite signs and negative
zero. [`cast_twice_iff`](../../examples/javascript/number_cast_laws.hthr)
generalizes the first two. For widths at most 53 the inner conversion
can be removed on all inputs exactly if the outer width is at most the
inner width, regardless of either signedness. A wider outer read exposes
the lost bit at 2 raised to the inner width. [`recover`](../../examples/javascript/number_residue.hthr)
justifies embedding the intermediate mathematical integer back into a
Number. Equality of the two evaluations includes exceptions and the
state left by a user-defined conversion hook.

## What changed in the draft?

The [draft](../../examples/javascript/draft-width.html) uses
`ToIntegerOrInfinity` followed by `ToFixedSizeInteger`. The same helper
also handles the two fixed-width BigInt conversions. [`via_number`](../../examples/javascript/draft_number_laws.hthr)
proves agreement including the infinities, which now reach the helper.

The draft's informative note quantifies over “any ECMAScript language
value”. The first argument of the helper is a *mathematical integer or
an infinity*. For example, a String is outside that domain.
[TC39 #4058](https://github.com/tc39/ecma262/pull/4058) proposes
“any valid `_int_`”. The [reader](../../scripts/ecma-import/width_notes.py)
checks that the pinned proposal changes just the note. The
[proofs](../../examples/javascript/draft_width_note.hthr) cover
the corrected statement, its example with the opposite signedness
and a separate statement for all language values. The last one explicitly
runs `ToIntegerOrInfinity` before applying the helper. This clarification
does not change a normative step or the algorithm correction count.

## Reproduce the comparisons

```sh
scripts/ecma-import/translate.py --check
scripts/ecma-import/draft.py
scripts/ecma-import/compare-number-words.py --engine node --replay
target/release/heather wire --only JSWord::greatest_input examples/javascript/number_gaps.hthr -o target/last.k1
target/release/heather replay target/last.k1
```

For a fresh check against the [proposal revision](https://github.com/tc39/ecma262/commit/e69c413ae279618c85fc6844efb23aa9dc1a9906),
supply its full `spec.html` to `draft.py --width-proposal`.
The release and draft snapshots and the [proposal excerpt](../../examples/javascript/proposed-width.html)
are available offline.

The [cases](../../scripts/ecma-import/number_word_probes.py) cover
every nonzero byte, every possible count of trailing zero bits in
nonzero 16- and 32-bit words, and both signs of each operand.
Each case tests the last exact input and the integer one period later,
or their negatives. It records both direct BigInt reads of the second
input, then separately checks typed arrays and DataView. It keeps the
first two numeric reads and asks whether each second read still agrees
with the corresponding BigInt cast. [`next_misses`](../../examples/javascript/number_word_probe.hthr)
proves the second pair must differ. The [certificate](../../examples/javascript/number_word_trials.hthr)
checks these observations. The storage paths are engine observations.
The model here covers conversions and makes no assumption about the
implementation of backing stores.

All 1,850 pairs agreed in Node.js 24 and 26, SpiderMonkey 128,
QuickJS 2025-04-26, upstream QuickJS at `f0fd61a8`, Chromium 156 and
Firefox 153. Both Rust checkers and Lean accepted the 10,892 entries. There were
no axioms or unfinished declarations.
