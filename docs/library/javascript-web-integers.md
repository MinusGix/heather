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

## Which version is read first?

`IDBVersionChangeEventInit` declares `oldVersion` before `newVersion`.
Try swapping them in this example. What matters is the order in which
Web IDL visits the members.

```js
let current = Symbol()
let init = {
    get oldVersion() { return current },
    newVersion: { valueOf() { current = 42; return 43 } }
}
let event = new IDBVersionChangeEvent("x", init)
event.oldVersion  // 42
event.newVersion  // 43
```

Web IDL visits inherited dictionaries first. At each level it sorts the
member names, **converting each value before getting the next one**.
The [generated program](../../examples/javascript/web_versions.hthr)
therefore reads `bubbles`, `cancelable`, `composed`, `newVersion`, then
`oldVersion`. Collecting all the values first would try to convert the
Symbol and throw. A null `newVersion` skips its numeric conversion. This
also leaves the Symbol in place.

[`VersionEvent::via_get`](../../examples/javascript/idl_binding.hthr)
connects these reads to `Get` on the original object with the actual
string keys. [`throwing`](../../examples/javascript/idl_event_calls.hthr)
shows that if converting `newVersion` throws, its state changes survive
and `oldVersion` goes unread. [`getter` and `both`](../../examples/javascript/idl_event_versions.hthr)
relate successful conversions to the two version getters. The scope is
the initialization dictionary and the resulting attributes for an
already converted event type. It leaves out allocation of the event,
realms, timestamps, dispatch and the database itself.

### Predicting the bytes

For a Number that truncates to −k with 1 ≤ k ≤ 2⁶³, round k / 2048
to the nearest integer d, breaking ties toward even. The first getter
returns **2⁶⁴ − 2048d**. Its binary64 word is **1087 × 2⁵² − d**.
Giving this Number to the constructor again returns the same Number
unless d is zero, in which case the second getter returns +0.
[`distance`](../../examples/javascript/idl_event_trials.hthr) proves the
word formula for both attributes on both trips. For example, −3072
and −5120 are ties on opposite sides of the same even d = 2.

[`IntegerGrid::binade`](../../examples/javascript/integer_word64.hthr)
computes the word for rounding an integer in a whole exponent block
using just a quotient and a remainder. It allows the rounding to carry
into the next block. [`mirror`](../../examples/javascript/integer_band.hthr)
proves that counting down from the even endpoint preserves the tie rule.
[`NumberBits::inverse`](../../examples/javascript/binary64_total.hthr)
recovers every JavaScript Number from its code. Both zeros and both
infinities have their own codes. NaN has one code, independent of payload.

The [probes](../../scripts/ecma-import/version_probes.py) use 24
magnitudes n. Each supplies −n, the next Number toward −∞ and the last
Number before −n − 1 in that direction. A [Heather certificate](../../examples/javascript/idl_event_cases.hthr)
checks the input bits and the four getter results for each of the 72
cases. Chromium 156.0.8078.79 and Firefox 153.5.1 agreed with all 72
and with all nine [conversion traces](../../examples/javascript/idl_event_order.hthr).

### Constructing an event and firing one

```js
let flags = { bubbles: true, cancelable: true }
new Event("x", flags).bubbles                  // true in both browsers
new IDBVersionChangeEvent("x", flags).bubbles  // false in both browsers
```

[IndexedDB](https://github.com/w3c/IndexedDB/blob/f9f83f196f8501429282ff1747ebcbe35d41381a/index.bs#L2132)
refers constructors to [DOM](https://github.com/whatwg/dom/blob/b86566b9cb3a6bd21feaf0ebc9e8c61a78f68111/dom.bs#L920).
DOM initializes matching attributes from the dictionary. Its getters
for `bubbles` and `cancelable` return those initial values. We assume
no extra event constructing steps for this interface. IndexedDB
separately specifies that when **firing** a version change event, both
attributes are set to false. [`like_firing`](../../examples/javascript/idl_event_flags.hthr)
shows exactly when the two initializations agree.

For all eight Boolean dictionaries both browsers returned false for
both attributes on the specialized constructor. That disagrees with
the model in six cases per browser. The ordinary `Event` control passed
all eight. `composed` participates in conversion but its getter uses an
internal flag and is outside the comparison.

Both browsers passed the [pinned IndexedDB Web Platform Test](https://github.com/web-platform-tests/wpt/blob/268d47fe0e5c674060fc32e088cf956d754715b0/IndexedDB/idbversionchangeevent.any.js)
in Window. It checks event types and versions during database operations.
It never gives the constructor custom flags.

### Reproducing the comparison

```sh
scripts/ecma-import/web_versions.py
scripts/ecma-import/web_versions.py --webidl path/to/webidl/index.bs --dom path/to/dom/dom.bs --indexeddb path/to/IndexedDB/index.bs
python3 scripts/ecma-import/test.py WebVersions Check.test_version_dictionary_and_getters_need_proofs

npm install --prefix target/ecma/browser --ignore-scripts --save-exact puppeteer-core@26.3.0
scripts/ecma-import/compare-versions.py --chromium /path/to/chromium --firefox /path/to/firefox --replay
node scripts/ecma-import/wpt.mjs --indexeddb /path/to/wpt --verify
node scripts/ecma-import/wpt.mjs --indexeddb /path/to/wpt chrome /path/to/chromium
node scripts/ecma-import/wpt.mjs --indexeddb /path/to/wpt firefox /path/to/firefox
```

The [reader](../../scripts/ecma-import/version_reader.py) pins the
three source files and checks the rules used by the [generator](../../scripts/ecma-import/web_versions.py).
The first command uses only the [offline projection](../../examples/javascript/web-versions.json).
The browser comparison uses detached events and exits nonzero on any
disagreement, including the six above. The WPT runner uses a temporary
profile and a fresh loopback origin so IndexedDB is available. It closes
the listener before running the pinned scripts offline.
