# Which integers round to this Number?

Try a value **two above 2⁵³**. The BigInt literals keep the inputs exact
until the conversion to Number.

```js
const n = 2n ** 53n + 2n;
[n - 1n, n, n + 1n].map(Number);
// [9007199254740992, 9007199254740994, 9007199254740996]

Number.isInteger(Number(n));      // true
Number.isSafeInteger(Number(n));  // false
```

Here the rounded Numbers are distinct. In fact **no other integer**
rounds to the middle one. The two adjacent inputs land exactly halfway
between representable Numbers. Their ties go outward, to even binary
significands. The middle Number has an odd significand.

[The 2026 note](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L32225-L32256)
describes a safe integer by uniqueness under rounding. The algorithm
uses a bound on the absolute value. These agree in one direction.
The same passage says every integer beyond each safe limit shares its
Number with another integer. The example refutes the upper claim, and
its negation refutes the lower claim. The collision examples at 2⁵³ and
−2⁵³ in the very same notes are consistent with this result.

[TC39 #4130](https://github.com/tc39/ecma262/commit/2860cb600cd8383ec038e115f4ac8b91974365fe)
changed all three explanatory paragraphs. The
[draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L32720-L32755)
uses the magnitude bound in the definition, keeps the forward implication
and says collisions *may* occur beyond the limits. The same executable
`Number.isSafeInteger` body serves both editions.

## What is proved?

| Theorem | Statement |
|---|---|
| [`JSNumber::integral_iff`](../../examples/javascript/integral_number.hthr) | The finite Number has mathematical value z exactly when the model returns z as its integer. Truncation alone would accept fractions. |
| [`Value::safe_iff`](../../examples/javascript/predicate_laws.hthr) | An accepted input is an integral Number of magnitude strictly below 2⁵³ and every such input passes. Both signed zeros pass. |
| [`SafeInteger::accepted`](../../examples/javascript/safe_limits.hthr) | For each accepted input, its integer has a Number value and no other mathematical integer rounds to that Number. |
| [`SafeInteger::isolated`](../../examples/javascript/odd_integer.hthr) | An odd significand at an integer with representable neighbors two units away can only be reached from that integer among integer inputs. |
| [`SafeInteger::signed`](../../examples/javascript/safe_examples.hthr) | Both signs of 2⁵³ + 4i + 2 for 0 ≤ i < 2⁵¹ have unique integer preimages, pass `isInteger` and fail `isSafeInteger`. |

The rounding relation uses Heather's
[`RoundsTo(binary64, NearestEven, …)`](../../lib/std/float/round/core.hthr).
It allows any rational representation of the mathematical integer.
It identifies the two signs of zero for the purpose of numerical
uniqueness. The implementation still distinguishes the two bit patterns.

For an accepted input n, **both n − 1 and n + 1 are representable**,
including the two endpoint cases. Any different integer is separated
from n by one of these neighbors. That rules out rounding to n. In the
other direction the [construction](../../examples/javascript/singleton_integer.hthr)
places the significand between two consecutive even significands and
separately constructs the upper endpoint 2⁵⁴, where the exponent changes.
`distinct` separates indices, and `outside` places every magnitude
at or above 2⁵³. The two signs give 2⁵² distinct counterexamples.

## Which integers are exceptions?

**Exactly 2⁵² integers** fail the test after conversion yet share their
Number with no other integer. Their magnitudes are 2⁵³ + 4i + 2 for 0 ≤ i < 2⁵¹. Both signs occur. For example,
let B stand for 2⁵³. The first few inputs show why being even is not enough.

| Integer input | Rounded value | Other integers with that result |
|---|---|---|
| B − 1 | B − 1 | None |
| B | B | B + 1 |
| B + 1 | B | B |
| B + 2 | B + 2 | None |
| B + 3 | B + 4 | B + 4, B + 5 |
| B + 4 | B + 4 | B + 3, B + 5 |
| B + 5 | B + 4 | B + 3, B + 4 |
| B + 6 | B + 6 | None |

The [spacing proof](../../examples/javascript/binary_spacing.hthr) works
directly with binary64 exponents and significands. From B up to 2B the
spacing is two. Only odd significands lose *both* midpoint ties. At 2B
the upper neighbor is four away, and above 2B every gap is at least
four. Each [exact value in this last region](../../examples/javascript/integer_collision.hthr)
also receives the preceding integer, even at the largest finite value.

A nonrepresentable integer in this range shares its result with the
integer at the rounded value. A positive integer rounding to infinity
shares its result with its successor. Negation carries the argument to
negative inputs. This exhausts the cases, including both exponent
boundaries. [`classification` and `complete`](../../examples/javascript/safe_roundtrip.hthr)
prove the two equivalences for every mathematical integer.

## A test using just the neighbors

```js
function shares(n) { // n is a BigInt
  const x = Number(n);
  return Number(n - 1n) === x || x === Number(n + 1n);
}
```

If two integers round to the same Number, so does every integer between
them. Any collision must therefore reach an immediate neighbor. The
arithmetic has to happen **before** conversion. The expression
`Number(n) + 1` can round differently from `Number(n + 1n)`. Take n = B + 1.
The first expression gives B, while the second gives B + 2.

* [`total` and `determinate`](../../examples/javascript/total_integer.hthr)
  connect the concrete dyadic rounder to the mathematical relation.
  `equal_iff` uses the translated `Number::equal` operation, including
  the two zero encodings and infinities. `safe_result` characterizes
  `Number.isSafeInteger(Number(n))` by the magnitude of the original integer.
* [`shares_iff` and `unique_iff`](../../examples/javascript/all_integers.hthr)
  prove that the two comparisons decide whether there is a collision.
  `disagreement` characterizes exactly when both `shares` and
  `Number.isSafeInteger` return false.
* [`count`](../../examples/javascript/safe_count.hthr) gives an explicit
  enumeration of these disagreements. The first 2⁵¹ indices give the
  positive cases, then the next 2⁵¹ give the negative cases. Each
  disagreement has exactly one index.

[`IntegerRounding::bridge`](../../examples/javascript/number_function.hthr)
connects this calculation to the translated `Number` function for every
BigInt, without any assumption about its size. It calls `Number` on the
input and both neighbors, applies the four predicates and compares
the outputs using `===`. These calls leave the state unchanged. The
conversion uses Heather's [binary64 rounding theorem](../../lib/std/float/round/real.hthr).
The argument values are supplied directly. Parsing source code is outside
this result.

## When conversion stops being finite

Two thresholds determine all the predicate outcomes after rounding a BigInt.
Write M = 2¹⁰²⁴ − 2⁹⁷¹ for the largest finite Number and
T = 2¹⁰²⁴ − 2⁹⁷⁰ for the midpoint between M and 2¹⁰²⁴.

| Original magnitude | `isFinite` | `isInteger` | `isNaN` | `isSafeInteger` |
| --- | --- | --- | --- | --- |
| Below 2⁵³ | true | true | false | true |
| At least 2⁵³ and below T | true | true | false | false |
| T or larger | false | false | false | false |

The [predicate theorems](../../examples/javascript/bigint_round.hthr)
hold for **every signed integer**. In particular `isInteger` detects
overflow just as well as `isFinite` on this domain, even when conversion
lost low bits. This does not hold on general Number inputs.

[`IntegerRounding::tail`](../../examples/javascript/overflow_limit.hthr)
proves that for any natural k, converting M + k gives M exactly when
k < 2⁹⁷⁰. That is 2⁹⁷⁰ inputs counting M itself. At k = 2⁹⁷⁰ the tie
goes to positive infinity because the significand of M is odd. The
proof computes M and T from Heather's binary64 format parameters.
[Negation](../../examples/javascript/safe_roundtrip.hthr) transfers a
rounding witness to the other sign.

### Comparing against JavaScript engines

The [fixture](../../scripts/ecma-import/integer-cases.js) runs all four
predicates on `Number(n)` and compares the results of converting `n` and
its two neighbors with `===`. The inputs travel as decimal strings and
become BigInts in the engine, preserving every low bit. Ten windows of
16 magnitudes cover zero, the transitions at 2⁵³ and 2⁵⁴, M, T and 2¹⁰²⁴.
Both signs are included, with zero counted once.

```sh
scripts/ecma-import/compare-integers.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py --engine node --group number-predicates target/ecma/test262
```

Each of Node 24 and 26, QuickJS, SpiderMonkey 128, Chromium 156 and
Firefox 153 agreed on 319/319 inputs. The comparison writes a Heather
equation justified by [`sample`](../../examples/javascript/integer_observations.hthr)
for each input and requires a proof of inequality for any differing observation.
The predictor uses integer arithmetic alone. A wrong prediction fails
the proof even if every engine agrees with it. The input adapters and
engine harness are tested separately from the theorem about the model.
The four shells each passed 68 runs from 34 pinned Test262 files,
including tests with non-numeric inputs.

## Which integers survive a round trip?

`BigInt(Number(n))` on a BigInt has three possible outcomes. It
returns n exactly, it returns another integer, or it throws a
`RangeError` because the conversion overflowed. A successful result
always survives another round trip.

```js
const f = n => BigInt(Number(n));
const x = 2n ** 53n + 1n;
f(x) === x;                       // false
f(f(x)) === f(x);                 // true
f(2n ** 1000n) === 2n ** 1000n;   // true
Object.is(Number(BigInt(-0)), -0); // false
```

For a nonzero input, let w be the bit length of its magnitude. Give
zero width 0. The [bit criterion](../../examples/javascript/bigint_grid.hthr)
says exactly when the result equals the input.

1. The width is at most 1,024.
2. All bits below the leading 53 are zero. Equivalently the magnitude
   is divisible by 2^max(w − 53, 0).

The first condition bounds the exponent. The second says when a binary64
significand can carry the integer exactly. For example, 2¹⁰⁰⁰ has a
single set bit. It survives, even though adjacent integers round to it.
The [round-trip proofs](../../examples/javascript/bigint_roundtrip.hthr)
derive the test from the rounding relation and the two translated calls.
In the other direction, every integral Number comes back strictly equal,
including −0, which returns as +0.

**Exactly 8,764,004,874,862,985,215 BigInts survive.** This count
includes zero once. For nonnegative inputs, shifts of zero cover the
2⁵³ integers from 0 through 2⁵³ − 1. Each shift from 1 through 971
adds 2⁵² significands with the leading bit set. That gives 973 × 2⁵²
magnitudes. Adding a negative copy of each nonzero magnitude gives
973 × 2⁵³ − 1.

[`IntegerRounding::count`](../../examples/javascript/bigint_count.hthr)
checks the arithmetic by giving two inverse maps. For magnitude m, write
k = max(width(m) − 53, 0). Its index is k × 2⁵² + ⌊m / 2ᵏ⌋. The
decoder recovers k from the index i as max(⌊i / 2⁵²⌋ − 1, 0).
Negative values occupy the second part of the range. The theorem
connects both inverses to the success result and unchanged heap of
the translated program for every host.

### Why does `BigInt(1)` work?

The [built-in](../../examples/javascript/bigint_conversions.hthr)
rejects a new target before touching the argument. As a function, it
first obtains a primitive using the Number hint. For Number values
it calls `NumberToBigInt`, which accepts integral Numbers and throws
`RangeError` otherwise. The abstract operation `ToBigInt` throws
`TypeError` on **all** Numbers. The two routes agree after obtaining
any other primitive. In particular, an invalid integer string throws
`SyntaxError`. The [conversion laws](../../examples/javascript/bigint_laws.hthr)
account for an effectful first conversion, including abrupt completion,
and rule out a second call to user code.

```sh
scripts/ecma-import/translate.py --show ToBigInt
target/release/heather check examples/javascript/bigint_count.hthr
target/release/heather wire --only IntegerRounding::count examples/javascript/bigint_count.hthr -o target/bigint.k1
target/release/heather replay target/bigint.k1
```

## Checking the notes as claims

[`safe_notes.py`](../../scripts/ecma-import/safe_notes.py) reads the
[release](../../examples/javascript/safe-integers.html) and
[draft](../../examples/javascript/draft-safe-integers.html) excerpts.
It checks the signs, decimal literals, exponents and both example
calculations against the two property values. The pinned grammar
recognizes the definition and the words that quantify the collision
claim. It translates “every” as universal and “may” as existential on
the indicated side of the boundary. In each case the text gives a
specific witness. Other wording needs review.

The generated [statements](../../examples/javascript/safe_note.hthr)
live separately from the handwritten [proofs](../../examples/javascript/note_laws.hthr).
Reading the notes adds no assumption to the model and does not change
the algorithm count.

| Claim | 2025 and 2026 | Draft after #4130 |
|---|---|---|
| Definition agrees with `Number.isSafeInteger` on every converted integer | Refuted | Proved |
| Every safe integer has a unique rounded value among integers | Proved | Proved |
| Collisions beyond each bound | “Every” refuted | “May” proved by example |
| ±2⁵³ and ±(2⁵³ + 1) round to ±2⁵³, respectively | Proved | Proved |

`SafeNote::release` proves three negations. `SafeNote::draft` proves
the new definition, guarantee and two possibility claims.
`SafeNote::examples` verifies the shared examples down to the value of
the result. Strengthening a generated existential to a universal is a
well-typed edit that breaks the draft proof. The importer tests check
this independently of the wording checks.

```sh
scripts/ecma-import/safe_notes.py
target/release/heather check examples/javascript/note_laws.hthr
```

Pass `--source` and `--draft` with the corresponding full `spec.html`
files to re-extract both excerpts. A full `review.py` comparison also
checks the three notes and reports the edition they match.

## Two routes from the specification

The [generated methods](../../examples/javascript/number_predicates.hthr)
test all eight language types directly. Objects, including boxed numbers
and objects with a throwing `valueOf`, cannot cause a call. This is why
the predicates have type `Value → Bool`. The global functions `isNaN`
and `isFinite` have different coercion behavior.

The [ecmarkup reader](../../scripts/ecma-import/predicate_model.py)
turns each test into a branch with a fallthrough. Only the successful
integral branch binds z for the conversion to its mathematical value.
The [ESMeta reader](../../scripts/ecma-import/predicate_tree.py) instead
evaluates the structured JSON for non-Numbers, NaN, infinities, fractions
and integers. It keeps z symbolic. Heather checks both translations
agree for every input. Both use the same checked integrality and range
operations. A [mutation test](../../scripts/ecma-import/test.py) lowers
the bound from 53 bits to 52 and checks that the generated code still
type-checks while the characterization fails.

```sh
scripts/ecma-import/translate.py --show Number.isSafeInteger
target/release/heather check examples/javascript/safe_examples.hthr
target/release/heather wire --only SafeInteger::first examples/javascript/safe_examples.hthr -o target/first.k1
target/release/heather replay target/first.k1
target/release/heather wire --only SafeInteger::count examples/javascript/safe_count.hthr -o target/count.k1
target/release/heather replay target/count.k1
```
