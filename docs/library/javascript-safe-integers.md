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
```
