# When can a decimal stop giving the same Number?

`100000000000000008191n` is the smallest positive BigInt for which
ECMA-262 permits the two conversions below to disagree. Every BigInt
of smaller magnitude gives the same answer on both paths. This includes
many integers that binary64 cannot represent exactly.

```js
const n = 100000000000000008191n
const a = Number(n)
const b = Number(n.toString())
BigInt(a)  // 100000000000000000000n
BigInt(b)  // 100000000000000000000n or 100000000000000016384n
a === b    // true on each of the seven builds tested
```

The [minimum theorem](../../examples/javascript/decimal_counterexample.hthr)
quantifies over implementations' choices. It makes no prediction that
a particular engine must exercise the extra latitude.
[The comparison](../../examples/javascript/decimal_effects.hthr)
calls the intrinsic Number function and BigInt method with their original
arguments. It proves the results and preservation of the initial heap.
This assumes an ordinary call to the intrinsics. User replacements and
property lookups with effects are outside this expression.

## Why 8191?

Write `B = 10²⁰`. This integer has the exact form `(5²⁰ × 2⁶) × 2¹⁴`.
Its significand is even. [The next larger binary64](../../examples/javascript/decimal_window.hthr)
is `B + 16384`, so the midpoint `B + 8192` rounds **down** to `B`.

Direct conversion rounds once. Parsing decimal text first applies
[RoundMVResult](https://tc39.es/ecma262/2026/#sec-roundmvresult).
At 21 digits that step can replace a nonzero final digit with zero
or carry one into the tens position. At offsets 8191 through 8199
the choices are `B + 8190` and `B + 8200`. These straddle the midpoint.

| Offset from B, inclusive | Direct Number | Number via decimal text |
|---|---|---|
| 0 to 8190 | B | B |
| 8191 to 8192 | B | Either endpoint |
| 8193 to 8199 | B + 16384 | Either endpoint |
| 8200 to 16384 | B + 16384 | B + 16384 |

The [lower bound](../../examples/javascript/decimal_minimum.hthr)
covers every smaller magnitude. For fewer than 21 digits, the extra
rounding step does nothing. From `B` through `B + 8190` even rounding
up to a multiple of ten stays below the midpoint.
[The upper end](../../examples/javascript/decimal_span.hthr) needs its
own argument. Rounding up to `B + 16390` goes past the endpoint but
stays well below the next midpoint.
[`DecimalWindow::nine`](../../examples/javascript/decimal_robust.hthr)
proves the exact interval for both signs.

## Can a single policy reverse two consecutive inputs?

Yes. An implementation can choose the upper point at offset 8191 and
the lower point at 8192. Writing `read(n) = BigInt(Number(n.toString()))`
for positive BigInts in this interval, that gives

```text
read(B + 8191) = B + 16384
read(B + 8192) = B
```

[`DecimalTrial::reversal`](../../examples/javascript/decimal_examples.hthr)
proves both inequalities and both readbacks for **one** policy.
The same file proves a stronger pair of results. `arbitrary` constructs
a policy from any assignment of the nine bits. `exhaustive` recovers a
bit assignment from any policy. Hence there are 2⁹ = 512 possible
tables. The choice is a function of the normalized unsigned coefficient.
The minus sign comes later, so the negative inputs use the same bits.

## A criterion for any size

For the magnitude `m` with `w` decimal digits, let
`d = 10^max(w − 20, 0)`. Divide `m` by `d` and round the quotient down
and up. Multiply each by `d` again. [These are exactly the two choices](../../examples/javascript/decimal_choices.hthr),
which coincide when `d` divides `m`. The
[significant digit proof](../../examples/javascript/significant_digits.hthr)
handles normalization, including zero and trailing zeroes.

[`IntegerText::robust`](../../examples/javascript/integer_routes.hthr)
says that direct and decimal conversion agree for every policy exactly
when those two integers round to the same Number. The result includes
overflow to infinity. Its premise is that the
[BigInt formatter](javascript-radix.md) actually returned a String.
That premise is [proved throughout this interval](../../examples/javascript/decimal_counterexample.hthr).

Three proof layers connect the criterion to execution.

1. [Reading the generated digits](../../examples/javascript/integer_text.hthr)
   through the imported grammar yields a choice of mathematical integer.
   This relates the same input to the two conversion algorithms.
2. [`Round::literal_correct`](../../examples/javascript/literal_rounding.hthr)
   proves rounding of an unsigned scaled literal for any positive base,
   shift estimate, format and rounding mode. The fast quotient and
   fallback implement the same mathematical rounding relation.
3. [`NumericText::binary_correct`](../../examples/javascript/binary_decimal.hthr)
   covers *every* decimal mantissa and exponent, including the shortcuts
   for zero, certain overflow and tiny magnitudes. It rounds the selected
   decimal exactly as required by nearest-even binary64. For a long input
   the selected decimal can already differ from the original rational.

## Check an engine

```sh
scripts/ecma-import/compare-decimal.py --engine node --replay
scripts/ecma-import/shell_tests.py --group decimal-integers --engine node /path/to/test262
target/release/heather wire --only DecimalWindow::optimal examples/javascript/decimal_counterexample.hthr -o target/minimum.k1
target/release/heather replay target/minimum.k1
target/release/heather check examples/javascript/decimal_examples.hthr
```

The [fixture](../../scripts/ecma-import/decgap-cases.js) visits both
signs at every offset from 0 through 16384. It compares `n.toString()`
and `String(n)` as a separate engine check. The formal comparison uses
the BigInt method. Returning through BigInt distinguishes the exact
endpoints without relying on the shortest decimal spelling of a Number.

The [reader](../../scripts/ecma-import/decimal_probes.py) validates the
decimal strings, equality flags, signs and offset order before grouping
adjacent identical answers. [`DecimalTrial::table`](../../examples/javascript/decimal_samples.hthr)
checks that the segments cover the entire interval without holes or
overlap and constructs a single policy explaining the results at every
offset. The test suite also submits alternate permitted tables and
deliberately impossible ones.

Chromium 156, Firefox 153, Node 24 and 26, SpiderMonkey 128 and two
QuickJS builds all produced the two segments ending at 8192 and 16384.
Every one of their 32,770 signed inputs gave agreement. Both Rust
checkers and Lean accepted the shared certificate.

The corresponding [Test262](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7)
selection covers 155 files for Number, BigInt and BigInt string
conversion. The five shell builds passed 310 runs each. For the two
QuickJS builds this uses the [realm host](../../scripts/ecma-import/qjs-realms.c)
for the cross-realm constructor test. An unextended shell lacks that
harness operation.
