# How many calls to codePointAt identify a string?

Try `"A😀\uD800"`. Its four UTF-16 units are `0041 D83D DE00 D800`.
The first surrogate starts a pair. The last one stands alone.

| Index | `at` | `charAt` | `charCodeAt` | `codePointAt` |
|---:|---|---|---:|---:|
| −1 | `"\uD800"` | `""` | `NaN` | `undefined` |
| 0 | `"A"` | `"A"` | 0x41 | 0x41 |
| 1 | `"\uD83D"` | `"\uD83D"` | 0xD83D | 0x1F600 |
| 2 | `"\uDE00"` | `"\uDE00"` | 0xDE00 | 0xDE00 |
| 3 | `"\uD800"` | `"\uD800"` | 0xD800 | 0xD800 |
| 4 | `undefined` | `""` | `NaN` | `undefined` |

Ask `codePointAt` at 0, 1, 3 and 4. The answer at 1 already determines
the unit at 2, and the answer at 4 rules out every longer string.
Replacing the last unit by U+FFFD would change the answer at 3.
[Web IDL's USVString conversion](javascript-strings.md) would lose that distinction.

## A proof about the actual return values

[`JSIndex::identify`](../../examples/javascript/access_identity.hthr)
proves that two strings are equal if and only if these calls give the
same results and final states. The list of indices is computed from
just the first string. The observer starts at zero, advances by two
for a result above 0xFFFF or one otherwise, and stops at `undefined`.
There are exactly *k* + 1 calls for *k* code points, counting each
unpaired surrogate once. No separate length query is needed.

1. [`JSIndex::call_at`](../../examples/javascript/access_laws.hthr)
   evaluates the method on String and Number primitives for arbitrary
   conversion hooks, formatting policy and initial state. The state is
   unchanged. The Number supplied to the method is exactly representable.
2. `hit` and `miss` separate the in-range Number from `undefined`.
   `extract_point` recovers every code point's natural value from the
   result without rounding. `UTF16::stride` proves that encoding this
   point gives exactly the width used by the [cursor](../../examples/javascript/cursor.hthr).
3. `recover` advances both cursors by that same width. The terminal
   query proves that both suffixes are empty. The [UTF-16 inverse](../../examples/javascript/code_point_laws.hthr)
   then gives equality of the original units. `safe` uses the length
   invariant to prove that even the last query fits below 2⁵³.

To check the theorem and export just what it uses, run these commands
from the repository root after building Heather.

```sh
target/release/heather check examples/javascript/access_identity.hthr
target/release/heather wire examples/javascript/access_identity.hthr --only JSIndex::identify -o target/identify.k1
target/release/heather replay target/identify.k1
```

## Can fewer calls suffice?

[`JSIndex::optimal`](../../examples/javascript/access_optimal.hthr) gives
the exact minimum among all lists of Number arguments that distinguish
a given String from every other one. The method is the only observation.
There is no length query, and no caller-supplied object that can reveal
the answer while converting itself to a Number.

| Length in UTF-16 units | Minimum for *k* code points |
|---|---:|
| Below 2⁵³ − 1 | *k* + 1 |
| Exactly 2⁵³ − 1 | *k* |

This includes the empty string, where a single query at zero is both
necessary and sufficient. At the theoretical maximum length the final
query always returns `undefined`, whatever the string. No implementation
is assumed to be able to allocate a string that large.

The [counterexample](../../examples/javascript/access_necessity.hthr)
for a skipped start changes the unit there to 0 or 1, whichever differs
from the old unit. The only earlier read with a chance of noticing is
the immediately preceding one. It could not have consumed this start
as the second half of a pair, and the replacement cannot be a trailing
surrogate. Reading from a later position still gives the same answer,
even from a unit that used to finish a pair. If the end was skipped,
append one zero unit instead.

[`JSIndex::exact_tests`](../../examples/javascript/access_minimum.hthr)
therefore requires precisely the starts and the end when an extension
is possible. Its converse follows from reconstruction. The resulting
list has no repeats. `optimal` maps arbitrary Number arguments through
the actual conversion, so repeating a position with different fractions
or using NaN in place of zero cannot beat the bound. The proof compares
the results and states of the actual method on primitive inputs.

```sh
target/release/heather wire examples/javascript/access_optimal.hthr --only JSIndex::optimal -o target/optimal.k1
target/release/heather replay target/optimal.k1
```

## Choosing queries without knowing the string

[`StringReader::read`](../../examples/javascript/access_learn.hthr)
starts with an empty list and index zero. It asks for one code point,
stores the result and adds its UTF-16 width to the index. It can stop
at the largest possible length without asking another question. At any
earlier position it stops on `undefined`. The proof relates each reply
to the remaining suffix, including pairs and lone surrogates.

The [observation model](../../examples/javascript/access_reader.hthr)
gives a deterministic reader any state type. It may finish with a list
of units or ask about a Number and choose a new state from the answer.
A trace records the calls and distinguishes a finished answer from a
timeout. `replay` shows that changing the hidden string while preserving
all answers on one trace preserves that entire trace. Consequently a
reader that never gives a wrong answer, even one that can time out,
must separate a string from every alternative whenever it succeeds.

`StringReader::optimal` proves the supplied reader returns the original
units using no more queries than **any** such successful reader.
`correct` gives its exact cost. `walk` accepts any sufficient fuel bound
for a suffix. The global bound in `learn` covers the largest String the
standard allows. These are counts of `codePointAt` calls, independent
of representation, internal running time and memory.

```sh
target/release/heather wire examples/javascript/access_learn.hthr --only StringReader::optimal -o target/reader.k1
target/release/heather replay target/reader.k1
```

## When can the methods replace one another?

[`JSIndex::numeric_at`](../../examples/javascript/access_compare.hthr)
proves `charCodeAt` and `codePointAt` give the same language value at
an in-range position exactly when a pair does not start there. At an
out-of-range position the two return `NaN` and `undefined` respectively.

[`JSIndex::factor`](../../examples/javascript/access_effects.hthr)
factors all four methods through one computation. Check the receiver,
convert it to a String, then convert the position to an integer or
infinity. Each method observes the same throw and state if a conversion
fails. If both conversions succeed, `text_after` proves that `at` and
`charAt` have identical results and final states exactly when the
**unadjusted** integer is in range. A negative position is never a
match. Even when both indices miss, `at` returns `undefined` and
`charAt` returns the empty String.

## Reading a position

[The importer](../../scripts/ecma-import/index_model.py) reads the
receiver checks, position calculation, bounds, miss value and successful
read from [the 2026 algorithms](../../examples/javascript/spec.html).
The per-step call index records why `CodePointAt` receives a valid
position in this particular String. At the Heather boundary
[`StringOffset`](../../examples/javascript/string_offsets.hthr) carries
this proof. An unknown bound or an unrecognized result stops translation.
Changing the source's miss from `NaN` to the empty String changes
[the emitted function](../../examples/javascript/string_access.hthr).

```sh
scripts/ecma-import/translate.py --show String.prototype.codePointAt
scripts/ecma-import/translate.py --uses CodePointAt
scripts/ecma-import/translate.py --show ToIntegerOrInfinity
python3 scripts/ecma-import/test.py StringIndex Check.test_index_errors_are_well_typed_but_break_the_proofs
```

[`ToIntegerOrInfinity`](../../examples/javascript/position.hthr) first
performs the potentially throwing `ToNumber`. Both zeros and NaN yield
the integer zero. Each infinity retains its sign and fails the bounds
check. For a finite Number the [truncation proof](../../examples/javascript/truncation.hthr)
uses its exact rational value. It divides the absolute numerator by
the positive denominator and restores the sign. `distance` and `interval`
prove the floor inequalities, `tiny` covers inputs strictly between
−1 and 1, and `exact` handles every integer. Thus `at(-0.9)` starts at
zero, while `at(-1.1)` asks for the last unit.

The mathematical definition of `truncate` lives outside the algorithm.
Extraction checks the entire equation and the accompanying sign rule.
The separate [ESMeta reader](../../scripts/ecma-import/unicode_tree.py)
checks the control flow, literals including negative zero, and both
infinity branches. ESMeta 0.7.3's result signature omits both infinities.
The audit reports the discrepancy and uses ECMA-262's type.
`compare-esmeta.py --strict-signatures` rejects the discrepancy.

For the reverse conversion [`JSNumber::of_index`](../../examples/javascript/integer_number.hthr)
constructs the significand and exponent of a binary64 Number. The
[round trip](../../examples/javascript/position_laws.hthr) holds for
every integer from zero through 2⁵³ − 1. This covers all JS string
indices, code points and code units. It makes no claim about rounding
arbitrary mathematical integers to binary64.

## Did the draft change negative indexing?

The [draft excerpt](../../examples/javascript/draft-index.html) at
`db75a09a` factors the conditional addition of the length out of
`String.prototype.at`. The [new helper](../../examples/javascript/draft_index.hthr)
only adds the length for a **finite** negative index. The release
also reaches that branch for −∞, where adding a finite length still
gives −∞. [`Draft::at_agrees`](../../examples/javascript/draft_index_laws.hthr)
compares the full computations for all receivers, indices and initial
states. This includes changes made by a conversion before it throws.
The edition checker generates both candidate definitions together so
that the caller actually runs the candidate helper.

```sh
scripts/ecma-import/draft.py
target/release/heather check examples/javascript/draft_index_laws.hthr
scripts/ecma-import/review.py /path/to/candidate/spec.html
```

The [tests](../../scripts/ecma-import/test.py) check that wrong infinity
signs, a missing relative adjustment, an inverted draft guard and a
wrong miss value still type-check in isolation but break client proofs.
Neither the reader nor the Python emitter is verified. These tests and
the independent parse check the translation boundary. The kernel proves
the laws about the generated programs.

## Compare the four reads in a JavaScript engine

```sh
scripts/ecma-import/compare-access.py --engine node --replay
scripts/ecma-import/compare-access.py --engine node --test262 target/ecma/test262
```

The [probe](../../scripts/ecma-import/access-cases.js) reads each string
at the same Number position four ways. A returned string travels inside
an object, so the string `"undefined"` cannot be mistaken for a missing
value. The bridge also keeps `NaN` and negative zero distinct and
preserves unmatched surrogates. The 586 cases cover positions from −1
through the length of 114 short strings, then add fractional positions,
negative zero, infinity, `NaN` and further out-of-range reads.

For example, `"A😀".at(-1.5)` reads the trailing surrogate. Truncation
towards zero gives −1, which `at` interprets relative to the end.
`charAt` uses −1 as is and returns the empty string.
[`exact_fraction`](../../examples/javascript/fraction_index.hthr)
constructs a finite binary64 value for ±n/2ᵈ and proves both its
rational value and its truncation under explicit bounds on n and d.
The [input reader](../../scripts/ecma-import/access_probes.py) admits
only exact dyadic fractions within those bounds, plus the three
non-finite cases. No decimal rounding is assumed.

[`UnicodeTrace::actual`](../../examples/javascript/access_observations.hthr)
links the four fields of a checked observation to the imported method
bodies, for any initial state and any choices of the hooks. Its inputs
are a primitive String and a primitive Number. The comparison checks
the proposed outputs in Heather. Engine execution and transport are
empirical checks. Test262 runs in the script shells separately and
includes object conversions.

QuickJS, SpiderMonkey, Node 24 and 26, Chromium and Firefox agreed on
all 586 rows each. The four shells each passed 164 runs from 82 pinned
Test262 files, including the `codePointAt` files from the earlier
Unicode checks.
