# When a Web IDL integer changes on the way back

```js
function version(x) {
    return new IDBVersionChangeEvent("x", {oldVersion: x}).oldVersion;
}

BigInt(version(-1))            // 18446744073709551616n
BigInt(version(version(-1)))   // 0n
```

This constructs two events in memory. It never opens a database.
`oldVersion` has Web IDL type `unsigned long long`. Converting −1 stores
2⁶⁴ − 1. Reading it as a JavaScript Number rounds up to 2⁶⁴. The next
conversion reduces that Number modulo 2⁶⁴, giving zero. Converting to
BigInt **after** the getter makes the exact integer in the Number easy
to print.

## When does this happen?

For **ordinary** Web IDL integer conversion, write `store` for the
integer in the binding, and `reflect` for the Number returned to
JavaScript. Compare one trip with two, using the same IDL type each time.

| What changed? | Necessary and sufficient condition |
|---|---|
| [The Number](../../examples/javascript/idl_exceptions.hthr) | The type is `unsigned long long` and −1025 < x ≤ −1. |
| [The stored integer](../../examples/javascript/idl_loss.hthr) | The type is `unsigned long long` and the truncated integer is negative and indivisible by 2048. |
| [Only the stored integer](../../examples/javascript/idl_hidden.hthr) | The previous condition holds and the truncated integer is below −1024. |

Here truncation goes toward zero, with both zeros, NaN and the infinities
mapped to 0 for ordinary conversion. The tests on the input use its
actual binary64 value. The Number comparisons distinguish the signs of
zero. Whenever the Number changes it goes from 2⁶⁴ to +0. A third trip
cannot change [the Number](../../examples/javascript/idl_stability.hthr)
or [the stored integer](../../examples/javascript/idl_behavior.hthr).

The closest invisible change to zero is **−1025**. The first stored
integer is 2⁶⁴ − 1025. Its Number rounds down to 2⁶⁴ − 2048. The second
write stores that exact value and the second getter returns the same
Number as the first. The IDL integers differ by 1023. `IDLInteger::closest`
and `edge` prove the bound and attain it.

### Why eleven bits?

The [signed case](../../examples/javascript/idl_wide.hthr) preserves
representability. If a truncated integer already fits in the signed
range it stays as it is. Otherwise taking the low bits preserves the
trailing zeroes needed at the new magnitude. This also works for
nonnegative inputs to an unsigned conversion.

For an input truncated to −k with 0 < k < 2⁶⁴, the unsigned result is
2⁶⁴ − k. At least one of k and 2⁶⁴ − k is at least 2⁶³. In that range
binary64 numbers are spaced by 2¹¹. Since k came from truncating a
Number, k itself is representable. So the stored result is representable
exactly when k is a multiple of 2048. At yet larger magnitudes those low
bits are already zero. `IDLInteger::retained` uses the
[word comparison](../../examples/javascript/number_agreement.hthr)
to prove that an inexact stored value cannot survive a second write.

The only way the Number can change is to round **out** of the unsigned
range. The [last two neighbors](../../examples/javascript/idl_power.hthr)
are 2⁶⁴ − 2048 and 2⁶⁴. At the midpoint, the
[even significand wins](../../examples/javascript/idl_threshold.hthr).
This accounts for k = 1024. Truncation accounts for the open endpoint
at −1025.

### Counting the inputs

[`IDLSpan::count`](../../examples/javascript/idl_count.hthr) gives a
bijection. `point` supplies a changing input for each index below
`size`, `rank` recovers the index, and `locate` recovers every changing
input. Flip the sign and count in [1, 1025). There are ten complete
blocks of 2⁵² Numbers from 1 to 1024. The first unit of the next block
contributes another 2⁴². That gives **45,040,394,320,216,064** inputs.

[`FloatIndex::order`](../../examples/javascript/float_rank.hthr)
relates the order on nonnegative finite values to a natural number
computed from the exponent and significand. Its
[inverse on normal blocks](../../examples/javascript/float_block.hthr)
uses division and remainder. The [two endpoints](../../examples/javascript/idl_span.hthr)
and the [interval proof](../../examples/javascript/idl_points.hthr)
specialize this construction to binary64.

## Following a JavaScript value through the conversion

[`Calls::web_integer`](../../examples/javascript/web_integers.hthr)
first runs the generated ECMA-262 `ToNumber`. It can call user code,
change state and throw. The IDL integer result is an exact mathematical
integer. Only the readback converts that integer to a Number.

| Mode | Behavior after `ToNumber` |
|---|---|
| Ordinary | [Truncate and reduce modulo the word size](../../examples/javascript/idl_words.hthr), then interpret the sign bit if necessary. |
| `[Clamp]` | [Saturate at the bounds and round ties to even](../../examples/javascript/idl_clamp.hthr). NaN gives 0. Infinities give the respective bounds. |
| `[EnforceRange]` | [Truncate before checking the range](../../examples/javascript/idl_enforce.hthr). A finite input succeeds precisely in the open interval (lower − 1, upper + 1). Nonfinite or out-of-range inputs cause TypeError. |

The two attributes use the safe integer bounds ±(2⁵³ − 1) for signed
64-bit values and [0, 2⁵³ − 1] for unsigned ones. Their successful
results [survive readback exactly](../../examples/javascript/idl_exact.hthr).
Ordinary conversion uses the full width.

[`IDLInteger::observed` and `attributed`](../../examples/javascript/idl_readback.hthr)
compare the complete runs, including exceptions and the resulting state.
A failed first conversion skips the second. For each 8-, 16- or 32-bit
type, ordinary conversion and readback agree with the
[corresponding ECMA-262 operation](../../examples/javascript/idl_effects.hthr).
[`as_byte`](../../examples/javascript/idl_calls.hthr) proves the same for
`[Clamp] octet` and `ToUint8Clamp`.

## What the importer checks

The [reader](../../scripts/ecma-import/idl_reader.py) reads all eight
argument and result conversions, `IntegerPart`, `ConvertToInt` and the
rules for the extended attributes in the
[pinned Web IDL source](https://github.com/whatwg/webidl/blob/fac975b6f6c86c94723696d68ab12e367d42091b/index.bs#L7413).
It preserves nested step numbers and superscripts in the
[offline projection](../../examples/javascript/web-integers.json).
The [generator](../../scripts/ecma-import/web_integers.py) obtains the
widths, signs and bound exponents from those steps. The implementation
of each recognized branch is reviewed Heather code. Unrecognized wording
or ordering stops regeneration. The proofs test that translation against
independent statements about truncation, words, rounding and effects.

```sh
scripts/ecma-import/web_integers.py
scripts/ecma-import/web_integers.py --webidl path/to/index.bs
python3 scripts/ecma-import/test.py WebIntegers Check.test_web_integer_modes_and_readback_need_proofs
```

The first command checks the pinned projection and generated source
offline. The second also checks the bytes of the full source. Add
`--write` to regenerate. The [tests](../../scripts/ecma-import/test.py)
change the sign boundary, reject a valid endpoint, round a tie the
other way and allocate the wrong error. Each edit is well typed and
breaks a corresponding proof.
