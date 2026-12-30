# When does rounding before a byte write change the answer?

```js
const byte = x => Uint8ClampedArray.of(x)[0]
byte(2.5)              // 2
byte(Math.round(2.5))  // 3
byte(3.5)              // 4
byte(Math.round(3.5))  // 4
```

There are **exactly 128 Numbers** for which these two paths differ.
They are `2*i + 0.5` for integers `0 <= i < 128`. The direct write
gives `2*i` and the extra rounding step gives `2*i + 1`.
This is a statement about the two Number conversions. Both paths start
with the same converted Number. Evaluating a JavaScript expression twice
could in addition change its value or throw.

[`JSRound::count`](../../examples/javascript/rounding_examples.hthr)
has a constructive proof. `point(i, ok)` makes the binary64 input
`(4*i + 1)/2` using an exact significand and exponent. `rank` reads
the direct byte and divides by two. Each index gives a disagreement and
comes back unchanged. Each disagreement gives an index in range and
reconstructs the **same Number**, including its sign. This also rules
out any extra inputs at zero or outside the byte interval.

## Two paths from the source

The [ecmarkup reader](../../scripts/ecma-import/rounding_model.py)
binds each temporary where the algorithm introduces it. It reads
the direction and guards in order, including the negative endpoint in
[`Math.round`](https://tc39.es/ecma262/#sec-math.round).
For [`ToUint8Clamp`](https://tc39.es/ecma262/#sec-touint8clamp)
it reads the saturation endpoints and checks both midpoint tests
and the parity test. The snapshot includes the prose definitions of
clamping, floor, truncation and integral Numbers. The reader checks
each definition and rejects ambiguous or duplicate inputs.

[The generated functions](../../examples/javascript/math_round.hthr)
first run `? ToNumber`. Their continuations operate on Numbers. The
[second reader](../../scripts/ecma-import/rounding_tree.py) checks
ESMeta's structured comparisons, including the signs of zero literals.
It checks six prose fragments at their positions in the tree. Four
name the final rounding directions, one takes the extended mathematical
value and one tests parity. These fragments are a manual interpretation
of the pinned text. A different direction or tie rule needs review.

The witnesses compare the original calls at arbitrary input, heap and
host with one `ToNumber` followed by a different computation. A
throwing conversion propagates the exception and its effects. On success
the [Math calculation](../../examples/javascript/math_round_laws.hthr)
rounds the exact rational value and restores the input sign if the
integer result is zero. [The byte calculation](../../examples/javascript/clamp_laws.hthr)
rounds first and then clips the integer. `round_clamp` proves this change
of order valid for any ordered integer endpoints and both tie policies.
NaN and infinities have their own branches.

The [edition comparison](../../scripts/ecma-import/review.py)
also checks the single-step tie fallback in ES2025 and the later draft's
shorter nonzero finite Number guard. Changing an inequality at `-0.5`
or replacing either tie rule keeps the functions well typed and breaks
the corresponding comparison proof.

## Why the 128 inputs are the only ones

For a finite `x`, use its exact rational value `q`. The following
conditions characterize the mathematical integer `z` before restoring
the sign of zero.

| Operation | Condition |
| --- | --- |
| `Math.floor` | `z ≤ q < z + 1` |
| `Math.ceil` | `z - 1 < q ≤ z` |
| `Math.trunc` | Floor for nonnegative inputs, ceiling for negative inputs |
| `Math.round` | `z - 1/2 ≤ q < z + 1/2` |
| `ToUint8Clamp` before clipping | `z - 1/2 ≤ q ≤ z + 1/2`, with strict inequalities if `z` is odd |

[Floor](../../examples/javascript/rational_floor.hthr) uses Euclidean
division by a positive denominator. [Truncation](../../examples/javascript/rational_truncation.hthr)
relates that computation to `ToIntegerOrInfinity`'s sign and magnitude
calculation. The [nearest-integer rules](../../examples/javascript/nearest_integer.hthr)
have unique answers. [The distance proof](../../examples/javascript/nearest_distance.hthr)
compares each selected integer to every competitor, including the
specified preference in the event of a tie.

[Representability](../../examples/javascript/rounding_range.hthr)
matters here. Each candidate is less than one unit away from the
input. Inside the interval from −2⁵³ to 2⁵³ its magnitude is at most
2⁵³, so it is representable. Outside this interval the binary64 spacing
already makes the input an integer, hence the only candidate is the
input itself. [Signed zero](../../examples/javascript/rounding_zero.hthr)
distinguishes `Math.round(-0.5)` from `+0`. Clamping maps both zeros
to `+0`.

The [tie proof](../../examples/javascript/rounding_ties.hthr) shows
that different answers force `q = t + 1/2` with `t` even. The lower
candidate is `t` and the higher one is `t + 1`. Clipping preserves their
difference exactly when `0 ≤ t < 255`. This leaves the 128 even integers
from 0 through 254. In the opposite order, any of the four Math functions
[preserves an already clamped byte](../../examples/javascript/clamped_math.hthr).
[`absorb`](../../examples/javascript/rounding_success.hthr)
also proves that a second Math rounding has no effect for any pair
of the four directions, including when the input is nonfinite.

## One observed difference

The binary64 immediately above `0.5` has bits `3fe0000000000001`.
Its mathematical value is `1/2 + 2⁻⁵³`. Its distance to 1 is strictly
less than its distance to 0. [`MathTrial::just_above_half`](../../examples/javascript/rounding_special.hthr)
proves that the byte must be 1, regardless of whether `Math.round`
was applied first.

```js
const x = 0.5000000000000001
const a = new Uint8ClampedArray(1)
a[0] = x
console.log([a[0], Uint8ClampedArray.of(x)[0], new Uint8ClampedArray([x])[0], Math.round(x)])
```

SpiderMonkey 128 produced `[0, 0, 0, 1]`. Node.js 24 and 26, QuickJS
2025-04-26 and upstream QuickJS at `f0fd61a8` produced `[1, 1, 1, 1]`.
The seven-build comparison uses `.of`. Those four builds, Chromium 156
and Firefox 153 matched all 1,557 cases. SpiderMonkey 128 matched
1,556. The comparison rejects the observed 0 even if a different
set of engines is used. This is evidence about specific builds and
storage paths. Only the Number conversions are formalized here.

## Reproduce the checks

```sh
scripts/ecma-import/translate.py --check
scripts/ecma-import/compare-rounding.py --engine node --replay
scripts/ecma-import/shell_tests.py --group math-rounding --engine node /path/to/test262
target/release/heather wire --only JSRound::count examples/javascript/rounding_examples.hthr -o target/count.k1
target/release/heather replay target/count.k1
```

The [case generator](../../scripts/ecma-import/rounding_probes.py)
selects `i + 0.5`, its predecessor and its successor for each byte
`i`, then repeats for the negatives. It adds integers, zeros, infinities,
NaN and both signed least subnormals. The [engine fixture](../../scripts/ecma-import/mathround-cases.js)
builds exact dyadics and returns the input bits as two words.
The driver cross-checks them using `nextafter` and predicts the outputs
using fractions. Each row records floor, ceiling, truncation, rounding,
the direct byte, and the byte after rounding.

The [grid proof](../../examples/javascript/rounding_grid.hthr) works
with the significand and exponent symbolically. The lower neighbor
of `0.5` needs a smaller step than the upper neighbor. The
[certificate](../../examples/javascript/rounding_samples.hthr)
reduces a result to the position relative to the midpoint, the sign
and the parity of the lower integer. [The observations](../../examples/javascript/rounding_probes.hthr)
preserve negative zero. The checker requires a proof for every proposed
answer and a proof of inequality for every distinct dissenting answer.
Both Rust checkers and Lean accepted the 8,624 entries for all seven
builds with no axioms or unfinished declarations.

The [Test262 group](../../scripts/ecma-import/shell_tests.py) pins
the 45 files for these four Math functions at
[`3bdf15a6`](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Math).
All five shells passed the 90 strict and non-strict runs each.

## Rounding twice

ECMA-262 specifies [Math.f16round](https://tc39.es/ecma262/#sec-math.f16round)
as a direct conversion to binary16. Inserting
[Math.fround](https://tc39.es/ecma262/#sec-math.fround) first can change
the result even when neither operation overflows.

```js
const x = 2 ** -25 + 2 ** -49
Math.f16round(x)               // 2 ** -24
Math.f16round(Math.fround(x))  // +0
```

The midpoint between zero and the smallest positive binary16 number
is `2 ** -25`. The extra term is half a binary32 step just above that
midpoint. The direct conversion rounds up. Binary32 rounds to the
midpoint, and binary16 then breaks the tie toward zero.

[The reader](../../scripts/ecma-import/rounding_model.py) checks the
argument conversion, the exits for NaN, signed zeros and infinities,
the target format, ties to even, and the use of the narrowed result
when widening back to binary64. [ESMeta](../../scripts/ecma-import/rounding_tree.py)
represents the last three instructions as prose. Its reader checks
the local bindings and reads the precision from the first conversion.
[The two proofs](../../examples/javascript/math_float_laws.hthr)
identify the Math result on **every Number** with the corresponding
Float16Array or Float32Array projection. The comparison also applies
through `ToNumber`, including exceptions and changes to the state.

### Exercising each midpoint

The [probe](../../scripts/ecma-import/cast-cases.js) starts with the
31,744 nonnegative finite binary16 patterns. For each one, it uses the
boundary with the next value, taking 65,520 as the overflow boundary.
It tests both signs, the midpoint and its two binary64 neighbours,
and both edges of the binary32 rounding interval with the next
binary64 value outside each edge. Spacing differs on the two sides
of the very first midpoint, a power of two. All comparisons preserve
the sign of zero.

[The driver](../../scripts/ecma-import/cast_probes.py) predicts which
endpoint each route selects using the parity of the lower endpoint.
These 444,416 observations per engine are a sample. They include
126,976 changes in each of Node 24, Node 26, Chromium 156, Firefox 153
and QuickJS at `f0fd61a8`. Both SpiderMonkey 128 and QuickJS 2025-04-26
lacked `Math.f16round`. Their binary32 observations all agreed.
Across the five command-line shells the two pinned Test262 groups
passed 90 runs for `fround` and 30 for `f16round` on the three shells
that provided it.

```sh
target/release/heather check examples/javascript/math_float_laws.hthr
python3 scripts/ecma-import/compare-casts.py --engine node
python3 scripts/ecma-import/shell_tests.py --group math-fround --engine node /path/to/test262
python3 scripts/ecma-import/shell_tests.py --group math-f16round --engine node /path/to/test262
```

### How much of a chain can we erase?

Read from the inside out. After the first `Math.f16round` every later
call is redundant. Two consecutive `Math.fround` calls have the same
effect as one. These rules leave four possibilities.

| Calls on a Number `x` | Result |
|---|---|
| None | `x` |
| Only `fround` | `Math.fround(x)` |
| The first call is `f16round` | `Math.f16round(x)` |
| At least one `fround` before the first `f16round` | `Math.f16round(Math.fround(x))` |

[The optimizer](../../examples/javascript/cast_plan.hthr) emits at
most two calls, preserves the result and reaches a fixed point.
There is a second idempotence result. On any Number input, running
the whole chain again on its own result leaves that result unchanged.

For example, given `x` with a stateful `valueOf`, the expression

```js
Math.fround(Math.f16round(Math.fround(Math.fround(x))))
```

can be shortened to `Math.f16round(Math.fround(x))`.
[FloatCast::optimize](../../examples/javascript/cast_effects.hthr)
proves equality of the result or throw **and the resulting state**.
An empty chain leaves its argument alone. A nonempty one makes one
potentially observable conversion. Every subsequent call receives
a Number. The proof starts at the built-in operations given their
argument. It assumes the program already resolved the functions.
It gives no permission to skip a property lookup that might run a
getter or find a replacement for a built-in.

### Why widening is exact

[FloatCast::back](../../examples/javascript/cast_back.hthr) proves
that converting to a sufficiently wide format and back preserves the
original value, including the sign of zero. A nonzero significand
moves to a normal binade of the wider format. The number of appended
zero bits depends on its actual bit length, so the proof includes
source subnormals. [Two widenings](../../examples/javascript/cast_compose.hthr)
compose to one. The [Math laws](../../examples/javascript/cast_math.hthr)
apply these facts to the two generated operations.

To analyze a narrowing we use [a single comparison](../../examples/javascript/cast_cross.hthr).
Write the lower endpoint of a gap as `m × 2^q`. Its midpoint is
`(2m + 1) × 2^(q − 1)`. In each of the three
[format pairs](../../examples/javascript/cast_formats.hthr) the wider
format represents that midpoint exactly. The magnitude rounds past
the lower endpoint if it exceeds the midpoint, or equals it and
`m` is odd. Rank zero is zero magnitude. Infinity comes immediately
after the last finite magnitude. This convention lets the same proof
cover both the underflow and overflow boundaries.

The proof follows the executable [rounding code](../../lib/std/float/round/core.hthr).
The [carry lemma](../../examples/javascript/cast_step.hthr) includes
both a change of exponent and the transition to infinity.
The [sticky bit](../../examples/javascript/cast_scale.hthr) distinguishes
a tie from a strictly larger input with the same retained bits.
[FloatCast::via_double](../../examples/javascript/cast_through.hthr)
then shows that widening a binary32 value to binary64 before rounding
to binary16 gives exactly the direct binary32 to binary16 result.
The counterexample above starts with an additional narrowing into
binary32.

```sh
target/release/heather check examples/javascript/cast_effects.hthr
python3 scripts/ecma-import/test.py -k rounding_chains
```

### How often do the routes disagree?

[HalfTrial::count](../../examples/javascript/half_count.hthr) gives
**17,042,430,230,528** distinct JavaScript Numbers. Given any index
from zero through 17,042,430,230,527, `point` constructs the Number
and a theorem proves the results differ. Given any such Number,
`rank` finds its unique index. Both directions are proved in Heather.
NaN, the two zeros and both infinities as inputs all give agreement.

For a fixed sign, take the nonnegative binary16 pattern `k` below a
boundary. Let `A` be the unsigned binary64 encoding of the midpoint
magnitude and let `R = 2^28`. Increase the input magnitude one
binary64 step at a time. The two routes first cross the boundary at
the following encodings.

| Lower pattern | Direct | Via binary32 | Encodings where they differ |
|---|---:|---:|---|
| Even | A + 1 | A + R + 1 | A + 1 through A + R |
| Odd | A | A − R | A − R through A − 1 |

The midpoint is exactly representable in binary32, with an even last
bit. A [half step in that format](../../examples/javascript/half_spacing.hthr)
spans `2^(53 − 24 − 1)` binary64 steps on the relevant side.
[The lower side](../../examples/javascript/half_prev.hthr) needs a
separate argument. At a power of two the spacing below is smaller.
Among these midpoints only the one above zero is a power of two,
and its pattern is even so the interval lies above it.

[Two successive boundaries](../../examples/javascript/half_direction.hthr)
have opposite parity. Crossing both in the same direction would
require the two lower patterns to have the same parity. Thus the
outputs are adjacent whenever they differ. The smaller output
magnitude identifies the [unique boundary](../../examples/javascript/half_locate.hthr).
There are `31 × 1024` boundaries per sign, including overflow,
each with exactly `2^28` inputs. Multiplying by two gives `31 × 2^39`.

[The lookup tool](../../scripts/ecma-import/cast_examples.py) uses that
numbering, starting with the positive sign and following each interval
outward from its midpoint. It computes both conversions using Python's
IEEE binary codecs. The final index maps to `-65519.998046875`.
Its direct result is `-65504` and the two-step result is `-Infinity`.

```sh
target/release/heather check examples/javascript/half_count.hthr
python3 scripts/ecma-import/cast_examples.py --index 17042430230527
python3 scripts/ecma-import/cast_examples.py --number 0x1.000001p-25
python3 scripts/ecma-import/compare-casts.py --engine node --search
```

[The engine search](../../scripts/ecma-import/castsearch-cases.js) starts
at the two endpoints and uses binary search on binary64 encodings.
It receives neither the predicted midpoint nor the width. On each of
the five implementations with `Math.f16round` above, all 126,976
crossing positions matched. Their distances summed to the proved
count on each implementation. Interpreting those observations as a
count for an engine assumes monotone rounding between the tested
points. The Heather proof establishes the result for the model
independently of any engine observations.

### Can one input distinguish all four forms?

Yes. Take the last input of the very first interval. As a binary64
it has significand `2^52 + 2^28` and exponent field 998. The
[concrete proof](../../examples/javascript/half_example.hthr) uses
Heather's internal exponent 997, which counts the first normal
binade from zero. It establishes all four results.

| Form | Result on `x = 2 ** -25 + 2 ** -49` |
|---|---|
| `AsIs` | `2 ** -25 + 2 ** -49` |
| `Just32` | `2 ** -25` |
| `Just16` | `2 ** -24` |
| `First32Then16` | `+0` |

In fact, [every disagreement](../../examples/javascript/half_midpoint.hthr)
puts the intermediate binary32 value exactly at the binary16
midpoint. Its two final answers are the adjacent values on either
side. That explains why the first interval gives such a small test.

[FloatCast::recognize](../../examples/javascript/half_complete.hthr)
recovers a chain's form from its output on `x`.
`FloatCast::equivalent_calls` proves a stronger test. For the same
built-in operations and conversion policy, two chains agree on
that one Number in one initial state **if and only if** they agree on
every JavaScript value in every initial state. Agreement includes
exceptions and the state following conversion. The probe itself
requires no object callbacks. The proof uses the earlier optimization
theorem to extend its conclusion to arguments that can run user code.

These claims concern the specified built-ins with a single input
value already evaluated. Replacing a property on `Math`, side effects
of looking up the function or re-evaluating an argument expression
would require separate reasoning.

```sh
target/release/heather check examples/javascript/half_complete.hthr
python3 scripts/ecma-import/test.py -k rounding_chains
```
