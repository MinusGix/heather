# How many bits does a JavaScript BigInt need?

```js
BigInt.asIntN(8, 128n)      // -128n
BigInt.asIntN(8, -128n)     // -128n
BigInt.asUintN(8, -128n)    // 128n
BigInt.asIntN(0, -128n)     // 0n
BigInt.asIntN(0, 1)         // throws TypeError
```

The two 8-bit methods keep the same bits. The signed read interprets
the high bit as having negative weight. Reducing the width to zero
always gives an empty word, but first the argument has to become a BigInt.
The abstract operation `ToBigInt` [rejects a Number](javascript-safe-integers.md#why-does-bigint1-work)
even when it represents an integer.

## When can the width change the value?

For a nonnegative integer n let w(n) be its binary length, with w(0) = 0.
The smallest width that lets `BigInt.asIntN` return its input unchanged is

| Input | Minimum signed width |
|---|---:|
| 0 | 0 |
| n > 0 | 1 + w(n) |
| −n − 1, for n ≥ 0 | 1 + w(n) |

For example, −128 needs eight bits while 128 needs nine.
[`BigN::asymmetric`](../../examples/javascript/bigint_examples.hthr)
proves that same one-bit difference for **every** power of two.
`BigInt.asUintN` preserves n precisely if n is nonnegative and the width
is at least w(n).

The [range and width proofs](../../examples/javascript/bigint_fast.hthr)
connect the arithmetic to the generated method. For any valid index,
`Calls::narrow_minimum` states exactly when the signed call on a BigInt
returns the original value with the original state. In particular
`BigInt.asIntN(Number.MAX_SAFE_INTEGER, -129n)` can return its input
without constructing a power of two with over nine quadrillion bits.
`Calls::fast_narrow_eq` checks the early return on the full computation.
A negative input to the unsigned method can require a very large result.
The mathematical model places no engine-specific limit on BigInt storage.

## When can the inner call disappear?

Consider two known, valid Number widths with n ≤ m. Either call below
can use either signedness.

```js
BigInt.asIntN(n, BigInt.asUintN(m, value))
BigInt.asIntN(n, value)
```

[`Calls::narrow_twice`](../../examples/javascript/bigint_width_laws.hthr)
proves equality of the results, errors and final states for **any** input
value. The outer call only reads bits the inner call preserved.
The proof first [narrows a bit vector](../../examples/javascript/bigint_cast.hthr),
then accounts for converting the original argument exactly once.

The restrictions on widths matter. At n = 9 and m = 8 an inner signed
read turns 255n into −1n. The final unsigned read gives 511n, while the
direct call gives 255n. And removing an object-valued width could remove
an observable conversion.

```js
const seen = [];
const bits = { valueOf() { seen.push("bits"); return 0; } };
const value = { valueOf() { seen.push("value"); return 1n; } };
BigInt.asUintN(bits, value);  // 0n
seen;                         // ["bits", "value"]
```

`bad_width` stops before the second conversion. On success,
`width_first` threads the state into that conversion. `width_zero`
shows that even a known zero result must retain the second conversion.
These statements start with the argument values. Evaluating the argument
expressions themselves is a separate part of JavaScript.

## How many bits must each intermediate keep?

Suppose each call of `x` and `y` returns a BigInt or throws. The widths
`n` and `m` are fixed, valid Numbers and the built-ins are the original
functions.

```js
BigInt.asIntN(n, BigInt.asUintN(m, x() * y()) + ~x())
```

For m ≥ n, [`BigProgram::fuse`](../../examples/javascript/bigint_laws_examples.hthr)
reduces this to three reads and n-bit arithmetic. Read x, y, then x
again. If the reads succeed with low words a, b, c, return the signed
value of `a * b + ~c`. Any throw stops the computation at that read and
retains the state there. In particular, a and c may differ.
`no_cancellation` exhibits a second read that throws, even in
`BigInt.asIntN(0, x() - x())`.

[`BigProgram::observe`](../../examples/javascript/bigint_context.hthr)
proves a general translation. Its [expression language](../../examples/javascript/bigint_compiler.hthr)
has effectful reads, literals, unary minus, complement, addition,
subtraction, multiplication, AND, OR, XOR, fixed natural powers and either cast. Every temporary can use
the final width n. A cast to at least n bits disappears. For m < n the
compiler keeps m low bits and then sign-extends or zero-extends them.
This also handles n = 0. It makes no assumption about the size of the
unbounded intermediate results.

The [proof](../../examples/javascript/bigint_rewrite.hthr) separates
sequencing from algebra. Each operation must commute with taking the
low n bits. The induction then transports that property through
successful reads, state changes and exceptional exits. The ESMeta
[expression reader](../../scripts/ecma-import/arithmetic_tree.py) checks the five
[translated methods](../../examples/javascript/bigint_arithmetic.hthr)
using explicit integer applications, independently of the
[ecmarkup expression parser](../../scripts/ecma-import/arithmetic_model.py).

There is a converse. [`contextual`](../../examples/javascript/bigint_equivalence.hthr)
proves that two input implementations agree in **every** such
expression at a fixed final width and signedness exactly when each
input agrees on the low bits, thrown values and resulting states
from every initial state. A context with a single read suffices to
detect a difference. For constant integers this is congruence modulo
2ⁿ. Either choice of final signedness gives the same equivalence.

This theorem begins with typed BigInt computations. It does not move
property lookups, resolve overloaded `+` or hoist the conversions of
object-valued arguments. A [signed right shift](#how-many-bits-does-a-shift-need)
requires a change of width. Two inputs that differ by 2⁸ agree on eight
bits, but `0n >> 1n` and `256n >> 1n` differ even after an eight-bit cast.

## How many bits does a shift need?

```js
-7n / 2n  // -3n
-7n >> 1n // -4n
-7n << -1n // -4n
```

BigInt division discards the fraction toward zero. The
[translated shift](../../examples/javascript/bigint_shifts.hthr)
rounds down. For k ≥ 0, [`divide_shift`](../../examples/javascript/bigint_shift_equiv.hthr)
proves exactly when `x / (2n ** k)` has the same result and final state
as `x >> k`. Either x is nonnegative or 2ᵏ divides x. An unsigned read
of a signed shift also has different semantics from `>>>`, which throws.

For a fixed nonnegative count k, suppose an implementation receives only
the low m bits of x. [`left_precision` and `right_precision`](../../examples/javascript/bigint_shift_precision.hthr)
give the **least** m sufficient for all integers x. A negative count swaps
the directions. Signed and unsigned result casts have the same bounds.

| Result to read | Minimum m for n > 0 | Minimum m for n = 0 |
| --- | ---: | ---: |
| Low n bits of `x << k` | max(n − k, 0) | 0 |
| Low n bits of `x >> k` | n + k | 0 |

For a right shift, 0 and 2ⁿ⁺ᵏ⁻¹ agree below bit n + k − 1. After the
shift, the highest retained bit distinguishes them. Conversely, adding
any multiple of 2ⁿ⁺ᵏ changes the floor quotient by a multiple of 2ⁿ
and leaves the Euclidean remainder unchanged. This works across zero.

[`window_bit`](../../examples/javascript/bigint_shift_right.hthr)
gives an implementation. To extract n bits starting at offset k,
read x as an **unsigned** word of width n + k, shift that word right
logically and retain n bits. The implementation reads bit k + i of x
at each output position i < n, even for negative x. In the other
direction [`pad`](../../examples/javascript/bigint_shift_left.hthr)
can start with a narrower word and prepend zeros before shifting left.

```js
BigInt.asUintN(8, (x() >> 13n) + (y() << 3n))
```

In [`mix_byte`](../../examples/javascript/bigint_shift_examples.hthr)
the calls return BigInts or throw. The implementation reads **21 bits**
from x and **5 bits** from y, then adds two 8-bit words. These are the
local requirements of the two shifts. A [`Plan`](../../examples/javascript/bigint_shift_program.hthr)
pairs a computation with its implementation at every width and a
proof relating their results, exceptions and state. `block` composes
the original expression language with these plans. Each occurrence of a
read executes again. At width zero [`discard`](../../examples/javascript/bigint_shift_examples.hthr)
eliminates the arithmetic and retains the computation that supplied x.
This is a translation of typed operations with fixed counts. It makes
no allocation or run-time guarantee for arbitrarily wide words.

The [probes](../../scripts/ecma-import/shift_probes.py) compare `x << k`,
`x >> -k` and `x >>> k`. The five shells, Chromium 156 and Firefox 153
agreed on all 1,576 inputs, including shifts of
up to 4,096 bits to the left. For sign extension the largest count is
2²⁵⁶ + 1. The [certificates](../../examples/javascript/bigint_shift_probe.hthr)
split the input or its complement into a quotient and a bounded low
field, so those counts require no giant powers of two. Both Rust checkers
and Lean accepted all equations.

## Can a bitwise loop run forever?

There are two different loops here. ECMA-262's `BigIntBitwiseOp`
*constructs* one result from low bits and always stops. A JavaScript
program that repeatedly *clears* a low bit can run forever.

```js
function count(x) {
  let n = 0n;
  while (x !== 0n) {
    x &= x - 1n;
    n++;
  }
  return n;
}
```

Given a BigInt x, [`halts`](../../examples/javascript/bigint_clearing_laws.hthr)
characterizes when n applications of the update have reached zero.
It happens exactly if x is nonnegative and n is at least the number of
ones in x. Zero stays zero. This proves a fact about the arithmetic
recurrence for BigInts. The loop syntax above illustrates how to use it.

For a negative input take `-13n`. The low four bits are `0011`.
The first two updates produce `-14n` and `-16n`. At that point the
four-bit word reads zero but the BigInt still has infinitely many
leading ones. [`after_two`](../../examples/javascript/bigint_bit_examples.hthr)
gives the rest of the sequence exactly. After another n updates the
value is −2⁴⁺ⁿ. More generally, if `x >> w` is −1n and the low w bits
contain c ones, [`tail`](../../examples/javascript/bigint_clearing_laws.hthr)
gives −2^(w + n − c) after any n ≥ c updates.

The reason is a [splitting law](../../examples/javascript/bigint_carry.hthr).
The first c steps exhaust the low w bits. From then on the loop acts on
the high part shifted back into place. For *any* input and *any* width,
[`repeated_count`](../../examples/javascript/bigint_popcount.hthr)
gives max(c − n, 0) ones remaining in that word. The distinction between
a zero word and a zero BigInt matters for tests like these.

```js
x !== 0n && (x & (x - 1n)) === 0n
x & ((1n << k) - 1n)
```

The [first test](../../examples/javascript/bigint_power_test.hthr)
recognizes precisely the positive powers of two among all BigInts.
The [second expression](../../examples/javascript/bigint_masks.hthr)
gives `BigInt.asUintN(Number(k), x)` when k is a BigInt between 0
and 2⁵³ − 1. These are mathematical identities on evaluated values.
A second [read](../../examples/javascript/bigint_bit_examples.hthr)
can change an expression such as `y() ^ y()` even though `y ^ y` on
a single BigInt value is zero.

## How does the specification extend the sign?

In the [2026 algorithm](../../examples/javascript/bigint_bitwise.hthr)
each iteration removes two low digits, computes a result digit, adds
its weight to the accumulator and advances the shift. Each operand
eventually becomes 0 or −1. The [termination proof](../../examples/javascript/bigint_loop_bound.hthr)
counts exactly max(h(x), h(y)) iterations. Here h(x) is the bit length
of x for nonnegative inputs and of `~x` for negative ones, with h(0) = 0.
That measure supplies the bound for structural recursion. The final sign
step still runs when both inputs start at 0 or −1. It subtracts the
next power of two if the infinite leading result bit is one.

The [loop invariant](../../examples/javascript/bigint_loop_invariant.hthr)
relates any accumulator and offset to a recursive binary expansion.
[`word_bitwise`](../../examples/javascript/bigint_bit_words.hthr)
then proves that the low n result bits coincide with Heather's n-bit
AND, OR or XOR for every n. This is the law used by the expression
compiler. Equality at all widths also implies [integer equality](../../examples/javascript/bigint_bit_operator.hthr).
A signed width large enough to read both integers back suffices.

The [draft](../../examples/javascript/draft-bitwise.html) inlines
the three single-bit operations, swaps the OR and XOR arms and
factors out the addition. [`DraftBits::lockstep`](../../examples/javascript/draft_bitwise_laws.hthr)
proves identical state after any number of iterations from any starting
state. `agreement` includes the separate sign dispatch and final answer.

The [engine comparison](../../scripts/ecma-import/bitwise_probes.py)
partitions the inputs and observed outputs at every bit transition.
The [certificate](../../examples/javascript/bigint_bitwise_probe.hthr)
proves a law for appending arbitrarily long runs of equal bits.
Unexpected output transitions survive encoding. All seven builds
agreed on all three results for 932 input pairs, including sign
boundaries at 2⁴⁰⁹⁶. Both Rust checkers and Lean accepted all equations.

## Can multiplication hide a lost bit?

[`Calls::narrow_twice_iff`](../../examples/javascript/bigint_optimal.hthr)
proves that n ≤ m is also necessary for removing a direct inner cast
on all inputs. If m < n, the witness 2ᵐ becomes zero inside the expression
and has a nonzero direct read, for any choice of signs.

Now insert a multiply and an addition.

```js
BigInt.asIntN(32, 8n * BigInt.asUintN(m, z) + b)
BigInt.asIntN(32, 8n * z + b)
```

The results agree for all BigInts z **exactly when m ≥ 29**,
for any BigInt b. At m = 28 and z = 2²⁸ the difference before the
final cast is 2³¹. Multiplication by 8 shifts three zeros into the low
bits, so losing the next three high bits is harmless.

[`BigN::affine_iff`](../../examples/javascript/bigint_affine.hthr)
gives the exact criterion for any multiplier a and offset b. Removing
the inner cast preserves the final read on every z iff 2ⁿ divides
a × 2ᵐ. The difference between z and the inner read is always a
multiple of 2ᵐ, and testing z = 2ᵐ forces that divisibility.
For a = 2ᵏ the condition is n ≤ k + m. Both signs are arbitrary.

## How does BigInt division round?

```js
-7n / 2n              // -3n
-7n % 2n              // -1n
-7n % -2n             // -1n
BigInt.asUintN(1, -7n) // 1n
```

The [translated division and remainder](../../examples/javascript/bigint_partial.hthr)
form an exact rational and truncate toward zero. No binary64 division
occurs. An independent [magnitude calculation](../../examples/javascript/bigint_quotient.hthr)
divides the absolute values and restores signs. For any nonzero divisor d,
the calculated quotient q and remainder r are the [unique pair](../../examples/javascript/bigint_remainders.hthr)
with all three properties below.

- x = qd + r.
- |r| < |d|.
- r is zero or has the sign of x.

For already evaluated BigInts, [`via_divide`](../../examples/javascript/bigint_division.hthr)
proves `x % d` agrees with `x - d * (x / d)`. This includes d = 0.
Both sides allocate the same `RangeError` in the same state and
retain the resulting state. Substituting expressions with getters for
x and d would duplicate their reads.

For d > 0, JavaScript’s pair agrees with Euclidean division iff x ≥ 0
or d divides x. Otherwise [`corrected`](../../examples/javascript/bigint_euclidean.hthr)
gives the Euclidean pair (q − 1, r + d). This explains a common idiom.

```js
const d = 2n ** BigInt(n);
((x % d) + d) % d
```

[`Calls::unsigned_modulo`](../../examples/javascript/bigint_modulo.hthr)
proves the expression on the second line equals `BigInt.asUintN(n, x)`
for every valid width n, given the mathematical BigInt d = 2ⁿ.
It includes width zero. The single `x % d` works exactly for nonnegative
x and exact multiples of d. Computing d itself can exceed an engine’s
BigInt size limit.

The [division probes](../../scripts/ecma-import/division_probes.py)
compare both operators on 1,119 operand pairs with dividends up to 8,193 bits.
The engines echo both decimal inputs and return decimal results or the
exception class for each operation. The [certificates](../../examples/javascript/bigint_division_probe.hthr)
construct the magnitudes as d = r + gap + 1 and x = qd + r, then apply
the chosen signs. The uniqueness theorem checks each proposed pair.
Separate zero-divisor cases check both allocations. The five shells in
the [width comparison](#can-an-unsigned-result-be-negative), Chromium
156 and Firefox 153 agreed on all pairs. Both Rust checkers and Lean
accepted the 1,119 equations.

## Can a compiler truncate the dividend first?

Fix a BigInt divisor d, an initial state and an allocator. Suppose only the
low m bits of x are available. When do they determine the low n bits of
the answer, any thrown value and the resulting state?
[`division_precision` and `remainder_precision`](../../examples/javascript/bigint_determination.hthr)
give necessary and sufficient conditions.

| Divisor | `x / d` | `x % d` |
|---|---|---|
| 0 | Always throws | Always throws |
| 1 or −1 | n ≤ m | Always zero |
| Magnitude greater than 1 | n = 0 | n ≤ m and 2ⁿ divides d |

One [pair of inputs](../../examples/javascript/bigint_separation.hthr)
proves both lower bounds in the last row. Compare −1 with
2ᵐ⁺¹ × |d| − 1. They agree in their low m bits. Their quotients are
zero and an odd integer. The remainders are −1 and |d| − 1.
Even one bit of the quotient can depend on arbitrarily high input bits.
For the remainder, [the converse](../../examples/javascript/bigint_precision.hthr)
uses x − r = qd. Whenever 2ⁿ divides d, the low n output bits are
exactly the low n input bits.

## Can the exponent use the same width?

A [fixed natural exponent](../../examples/javascript/bigint_power.hthr)
lets the compiler keep only n bits of the base and of each product.
The exponent remains a separate natural number. There is no general
finite precision bound on a variable exponent. At any proposed width m,
0 and 2ᵐ have the same low bits but `0n ** 0n` is 1n and raising 0n
to 2ᵐ gives 0n. [`unbounded_exponent`](../../examples/javascript/bigint_division_examples.hthr)
proves the distinction at every positive output width.

The [other exits](../../examples/javascript/bigint_errors.hthr) are observable
even with no output bits. A negative exponent allocates a `RangeError`.
Unsigned right shift on BigInts always allocates a `TypeError`. Its
success type in Heather is `Empty`.

## Which widths reach the value hook?

```js
const seen = [];
const v = {
  get [Symbol.toPrimitive]() {
    seen.push("get");
    return hint => { seen.push(hint); return 1n; };
  }
};
BigInt.asIntN(-0.5, v)  // 0n, seen is ["get", "number"]
seen.length = 0;
BigInt.asIntN(-1, v)    // throws RangeError, seen is []
```

For either width method, suppose `ToNumber(bits)` succeeds and leaves
the heap in state t. [`Calls::reaches_value`](../../examples/javascript/bigint_entry_laws.hthr)
proves exactly when `ToIndex` succeeds and `ToBigInt(value)` starts
in t. The answer is **NaN or a finite Number in the open interval
(−1, 2⁵³)**. Both infinities fail. Outside that set the method
allocates a `RangeError` in t, before reading the value hook.
An error in the first conversion is propagated unchanged.

Why the open lower bound? `ToIntegerOrInfinity` truncates toward zero.
The [interval proof](../../examples/javascript/bigint_boundaries.hthr)
compares the numerator of the exact rational value with its positive
denominator. On the negative side the magnitude must be strictly below
one. On the nonnegative side the integer quotient must be below 2⁵³.
This gives the test before division, including either signed zero.
[`Calls::below_zero`](../../examples/javascript/bigint_entry_laws.hthr)
specializes the two outcomes to exact negative dyadics. When the
resulting width is zero the hook can still throw.

The [six entry points](../../scripts/ecma-import/bigentry-cases.js)
are the `BigInt` function, an attempt to construct it, both width
methods and the two fixed conversions observed through typed arrays.
The [trace model](../../examples/javascript/bigint_ordered.hthr)
records each getter and method call separately. It checks the receiver
and the `"number"` hint. A throw in a getter, a throw in a method,
a fresh built-in error and a successful integer have distinct results.
The [boundary cases](../../examples/javascript/bigint_fractional.hthr)
include both 2⁵³ − 1 and 2⁵³ with a returning or throwing second hook.
All 640 traces agreed across seven builds. Both Rust checkers and Lean
accepted the certificates for the classifications and the theorem.

## Two translations and one draft change

The [ecmarkup reader](../../scripts/ecma-import/bigint_model.py)
checks the two arguments in order, binds the residue of Euclidean
division, and checks the exponent in every use of the modulus.
The [generated methods](../../examples/javascript/bigint_width.hthr)
use [integer arithmetic](../../examples/javascript/bigint_bits.hthr).
Writing M = 2ʷ, the sign test is 2r ≥ M. This works at w = 0, where
the original threshold is ½ and the only residue is 0.

Independently, the [ESMeta reader](../../scripts/ecma-import/width_tree.py)
recognizes the bit width, sign test and adjustment directly in the
structured expressions. It emits a Heather statement using
`BitVec::of_int`, `to_nat` and `to_int`. The
[word proofs](../../examples/javascript/bigint_mod.hthr) justify
both reads for every integer, including negative multiples of the
modulus. The ESMeta agreement statements include the effectful calls.

The [pinned draft](../../examples/javascript/draft-width.html) moves
`ToBigInt64` and `ToBigUint64` to a [shared helper](../../examples/javascript/draft_width.hthr).
It requires a positive width. The translation uses k for the highest
bit position and k + 1 for that width. The
[agreement proof](../../examples/javascript/draft_width_laws.hthr)
checks both 64-bit callers and the helper's handling of infinities.
`Draft::fixed_bits` formalizes the note in step 3. Subtracting the
modulus can change the mathematical integer and leaves its word
unchanged. The proof holds for any positive width.

## Can an unsigned result be negative?

`BigN::cast_iff` gives a way to generate tests. At width w, two inputs
give the same signed result exactly when their difference is a multiple
of 2ʷ. The same equivalence holds for unsigned results. This includes
width zero, where any two integers differ by a multiple of one. The
[proof](../../examples/javascript/bigint_residues.hthr) goes through the
word, so it works for negative multiples too.

In particular, `-1n` is congruent to 2ʷ − 1. The
[method laws](../../examples/javascript/bigint_shot_laws.hthr) prove
that `BigInt.asUintN(w, -1n)` returns 2ʷ − 1 for every valid positive
width. At width 64 they also equate the two methods to `ToBigInt64`
and `ToBigUint64` on *any* argument, with the same effects and abrupt
completions.

```js
BigInt.asUintN(64, -1n) < 0n       // false
BigUint64Array.of(-1n)[0] < 0n     // false
```

On QuickJS 2025-04-26 the first expression was true and the second
false. The values were −1 and 18,446,744,073,709,551,615. The sign
test isolates the difference from decimal printing. Both expressions
gave false on [QuickJS f0fd61a8d](https://github.com/bellard/quickjs/commit/f0fd61a8dcbd85ab6cacd6fb48bef919c0bb6930).

The [fixture](../../scripts/ecma-import/bigwidth-cases.js) reads
each input signed and unsigned, then rereads each result the other
way. It crosses sign and wrap boundaries through 4,096 bits. Forty
cases use one-element typed arrays to observe the fixed conversions.
The model covers those conversions. The typed array constructors
and storage operations are outside this proof.

| Engine | All four results agree |
| --- | ---: |
| QuickJS 2025-04-26 | 915/1,075 |
| QuickJS f0fd61a8d, SpiderMonkey 128, Node 24 and 26, Chromium 156 and Firefox 153 | 1,075/1,075 each |

In 128 of the 160 disagreements both unsigned reads were negative.
In the other 32 only the unsigned read of the signed result was
negative. All 40 typed array cases agreed on every engine.

The [comparison](../../scripts/ecma-import/width_probes.py) checks
the echoed input and encodes each decimal result independently by
its distance from an endpoint. Each prediction needs a
[proof](../../examples/javascript/bigint_shots.hthr), even if every
engine returns it. A different observation needs an inequality proof
too. The sign alone can witness an inequality without evaluating a
4,096-bit division. The two Rust kernels and Lean replayed all
1,075 equalities and 160 inequalities. The comparison exits nonzero
on the old engine so a regression stays visible.

## Reproduce the checks

```sh
scripts/ecma-import/translate.py --show BigInt.asIntN
scripts/ecma-import/draft.py
target/release/heather check examples/javascript/bigint_examples.hthr
target/release/heather wire --only Calls::narrow_twice examples/javascript/bigint_width_laws.hthr -o target/narrow.k1
target/release/heather replay target/narrow.k1
target/release/heather wire --only BigProgram::fuse examples/javascript/bigint_laws_examples.hthr -o target/fuse.k1
target/release/heather replay target/fuse.k1
target/release/heather wire examples/javascript/bigint_division_examples.hthr -o target/division.k1
target/release/heather replay target/division.k1
target/release/heather wire examples/javascript/bigint_shift_examples.hthr -o target/shifts.k1
target/release/heather replay target/shifts.k1
scripts/ecma-import/compare-shifts.py --engine node --replay
target/release/heather wire examples/javascript/bigint_bit_examples.hthr -o target/bitwise.k1
target/release/heather replay target/bitwise.k1
scripts/ecma-import/compare-bitwise.py --engine node --replay
scripts/ecma-import/compare-widths.py --engine node --replay
scripts/ecma-import/compare-division.py --engine node --replay
scripts/ecma-import/compare-bigentries.py --engine node --replay
scripts/ecma-import/shell_tests.py --group bigint-conversions --engine node /path/to/test262
scripts/ecma-import/shell_tests.py --group bigint-operators --engine node /path/to/test262
```

The [Test262 group](../../scripts/ecma-import/shell_tests.py) pins
the 22 immediate tests for `BigInt` and 14 for each width method,
including their harness dependencies. Both QuickJS builds,
SpiderMonkey 128 and Node 24 and 26 each passed all 100 runs in strict and non-strict
modes. A second group pins the 75 files matching `*bigint*.js` in
14 operator directories. All five builds passed all 150 runs, including
mixed operands and conversions beyond the typed expression language.
These tests exercise each engine. The arithmetic and effect
proofs quantify over every input to the model.
