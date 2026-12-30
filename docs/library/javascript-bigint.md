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

## Reproduce the checks

```sh
scripts/ecma-import/translate.py --show BigInt.asIntN
scripts/ecma-import/draft.py
target/release/heather check examples/javascript/bigint_examples.hthr
target/release/heather wire --only Calls::narrow_twice examples/javascript/bigint_width_laws.hthr -o target/narrow.k1
target/release/heather replay target/narrow.k1
scripts/ecma-import/shell_tests.py --group bigint-conversions --engine node /path/to/test262
```

The [Test262 group](../../scripts/ecma-import/shell_tests.py) pins
the 22 immediate tests for `BigInt` and 14 for each width method,
including their harness dependencies. QuickJS, SpiderMonkey 128
and Node 24 and 26 each passed all 100 runs in strict and non-strict
modes. These tests exercise each engine. The arithmetic and effect
proofs quantify over every input to the model.
