# What distinguishes a TypedArray element?

Suppose we can ask how many bytes the element occupies, whether
ECMAScript considers it unsigned, and whether its type qualifies for
a no-tear access at a given memory order. Can we recover the type?

**Yes, exactly at `seq-cst`.** At `init` and `unordered`, only
`BigInt64` and `Float64` have identical answers. Both occupy eight bytes,
both fail the unsigned test, and neither passes the no-tear test at
these orders. At `seq-cst` the BigInt passes.

| Element types | Bytes | Unsigned | No tear at `seq-cst` | No tear at `init` or `unordered` |
|---|---:|---|---|---|
| Int8, Int16, Int32 | 1, 2, 4 | No | Yes | Yes |
| Uint8, Uint16, Uint32 | 1, 2, 4 | Yes | Yes | Yes |
| Uint8Clamped | 1 | Yes | No | No |
| BigInt64 | 8 | No | Yes | No |
| BigUint64 | 8 | Yes | Yes | No |
| Float16, Float32, Float64 | 2, 4, 8 | No | No | No |

[`ArrayElement::identify`](../../examples/javascript/element_identity.hthr)
is an executable decoder. The theorem `found` proves what it returns
for every real input. Theorem `same_key` gives the exact equivalence
classes. At either weaker order, replace `BigInt64` by `Float64`.
Two types have equal answers if and only if the resulting types are
equal. Theorem `separates` states the result about the memory order.

These are questions about specification records. JavaScript has no
getter for the no-tear flag. The claim concerns
[`IsNoTearConfiguration`](https://tc39.es/ecma262/2026/#sec-isnotearconfiguration).
Whether a memory event gets that flag also depends on how the access
is performed. There is no claim about scheduling, synchronization or
the traces of concurrent agents.

## Three ways to check the translation

1. The [table reader](../../scripts/ecma-import/element_table.py)
   visits every row, checks the name and intrinsic, and records the
   element type, byte count and optional integer conversion. Width and
   conversion must agree with the description. The [index](../../examples/javascript/README.md#typedarray-constructors)
   links each row to the pinned standard. The model of `TypedArrayElementType`
   and `TypedArrayElementSize` takes the value of the object's
   `[[TypedArrayName]]` slot, the only part of the object they inspect.
2. The [step reader](../../scripts/ecma-import/element_model.py)
   produces both a [decision tree](../../examples/javascript/choice_rule.hthr)
   and specialized [Heather functions](../../examples/javascript/typed_array.hthr).
   For example, `IsUnsignedElementType` searches a list of tags in one
   and matches directly on the element type in the other. The generated
   proof relates the two for every input. The no-tear rule calls the
   interpreted classifiers on one side and their compiled versions on
   the other. A [separate reader](../../scripts/ecma-import/element_tree.py)
   translates ESMeta's four structured decisions. ESMeta leaves both
   table lookups as text. Only the ecmarkup reader extracts the rows.
3. The [classification laws](../../examples/javascript/element_laws.hthr)
   independently calculate the three predicates from the conversion
   column. A wrong tag can survive a compiler check if both the tree
   and its compiled form use it. It still has to agree with the
   conversion column. The [mutation tests](../../scripts/ecma-import/test.py)
   change both sides, as well as changing just the compiled function.

## Comparing editions

The [release](https://tc39.es/ecma262/2026/#sec-isnotearconfiguration)
permits the BigInt case when the order is neither `init` nor `unordered`.
The [reviewed draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L45512-L45525)
requires `seq-cst`. The [review tool](../../scripts/ecma-import/review.py)
generates separate definitions and checks their agreement for all
element types and all orders. Adding an order would require revisiting
the proof. The comparison also checks the constructor table in both
directions even if the text of the lookup steps is unchanged.

```sh
scripts/ecma-import/translate.py --show IsNoTearConfiguration
scripts/ecma-import/translate.py --uses IsBigIntElementType
target/release/heather check examples/javascript/element_identity.hthr
python3 scripts/ecma-import/test.py -k element
```

## One string, twelve readings

Give every constructor a fresh one-element array and assign the same
string to index zero. Which string makes all twelve results distinct
under `Object.is`?

```js
function read(C, text) {
  const a = new C(1)
  a[0] = text
  return a[0]
}

const text = "-4295033089"
read(Int16Array, text)       // -257
read(Uint16Array, text)      // 65279
read(BigInt64Array, text)    // -4295033089n
read(Float64Array, text)     // -4295033089
```

**Eleven UTF-16 code units suffice, and no shorter string works.**
The literal `"-4295033089"` is the **only** spelling that minimizes
both length and absolute BigInt value while separating all twelve views.
The same example minimizes the absolute value given by
`StringToBigInt`. Among integers of that magnitude only the negative
one works. The proofs allow every ECMAScript numeric rounding policy.

| Constructor | Reading | Bytes in big-endian order |
|---|---:|---|
| Int8Array | −1 | `ff` |
| Uint8Array | 255 | `ff` |
| Uint8ClampedArray | +0 | `00` |
| Int16Array | −257 | `feff` |
| Uint16Array | 65279 | `feff` |
| Int32Array | −65793 | `fffefeff` |
| Uint32Array | 4294901503 | `fffefeff` |
| BigInt64Array | −4295033089n | `fffffffefffefeff` |
| BigUint64Array | 18446744069414518527n | `fffffffefffefeff` |
| Float16Array | −∞ | `fc00` |
| Float32Array | −4295033344 | `cf800081` |
| Float64Array | −4295033089 | `c1f0001010100000` |

Two details matter. Signed and unsigned readings of the same bits can
differ. And the BigInt `-4295033089n` differs from the Number
`-4295033089` even though the mathematical integers coincide.
Using a string lets the BigInt and Number paths both succeed.

### Why this integer?

* The [word theorem](../../examples/javascript/word_witness.hthr)
  works for any descending list of positive bit widths. Require each
  signed reading to differ from its unsigned partner and from the
  previous signed reading, starting with the input. For a negative
  input these conditions can all hold exactly when successive widths
  differ by at least two. They already imply [strict ordering](../../examples/javascript/word_order.hthr)
  of the signed and unsigned readings on opposite sides of zero.
* The [least magnitude](../../examples/javascript/word_ladder.hthr)
  is one plus the sum of the periods. For 32, 16 and 8 bits that is
  `1 + 2^32 + 2^16 + 2^8`. Moving one unit toward zero makes Int8,
  Uint8 and Uint8Clamped all read zero. This leaves ten distinct
  readings.
* The [float proof](../../examples/javascript/array_floats.hthr)
  checks the two other formats. At this magnitude binary32 has a
  spacing of 512. The magnitude is 257 past one grid point and 255
  short of the next, so it rounds **away** from zero. Binary16 has
  already overflowed at the tie 65520. Binary64 is exact.
* [The lower bound](../../examples/javascript/array_minimum.hthr)
  needs only seven pairs. The two 64-bit BigInt views agree on
  nonnegative integers below `2^63`. For a negative string the
  [two grammars](../../examples/javascript/integer_aliases.hthr)
  force a decimal spelling. Adding whitespace or leading zeros cannot
  change the Number path. This covers all strings that both paths
  accept, including those the formatter would never emit.
* [Counting scanner actions](../../examples/javascript/integer_length.hthr)
  bounds ten code units by ten hex digits, or just nine decimal digits
  when a minus sign is present. The latter give a magnitude below
  `2^30`. See `ArrayTrial::shortest` and `closest` in
  [array_shortest.hthr](../../examples/javascript/array_shortest.hthr).
* [Equality in the length bound](../../examples/javascript/integer_spelling.hthr)
  forces every scanner step to contribute a digit or the initial
  minus. No room remains for leading zeros, surrounding whitespace
  or a radix prefix. The [digit evidence](../../examples/javascript/digit_spelling.hthr)
  relates a digit to the code unit actually consumed. It catches
  mistakes even if the substituted digit still fits the radix.
  `NumericText::unique_negative` applies to any negative BigInt of
  at least `n + 1` decimal digits given at most `n + 2` code units.
  [ArrayTrial::unique](../../examples/javascript/array_unique.hthr)
  combines this result with both bounds, for every decimal policy.

### What was checked

`ArrayTrial::twelve` concerns [value projections](../../examples/javascript/element_convert.hthr).
It uses the generated string parsers, constructor table, integer
operations, `Object.is` and the library's IEEE conversions. The
[call proof](../../examples/javascript/element_calls.hthr) discharges
the normal completion of each integer operation on the required kind
of numeric value. The [width proof](../../examples/javascript/element_width.hthr)
also checks the size column against each operation. The model here
assumes a valid index and an ordinary successful store followed by
a read with no intervening write.

The table gives concrete engine readings and bytes. The
[comparison](../../scripts/ecma-import/compare-elements.py) checks
them independently using integer arithmetic and IEEE packing. It
checks both byte orders on unaligned DataView accesses, including
sentinels on either side. DataView lacks a clamped setter. This
experiment checks the storage path separately from the projection
theorem.

```sh
target/release/heather check examples/javascript/array_unique.hthr
python3 scripts/ecma-import/test.py -k ElementProbeTests
python3 scripts/ecma-import/compare-elements.py --engine node
```

All 187 strings per engine agreed in Chromium 156, Firefox 153,
Node 24, Node 26 and upstream QuickJS at `f0fd61a8`. SpiderMonkey 128 and QuickJS
2025-04-26 agreed on the eleven available constructors. The comparison
reports the missing Float16Array explicitly. The shell and browser
arguments can be combined in a single invocation.

## Through the bytes

The low 32 bits of `-4295033089` are `0xfffefeff`. An Int32 write in
little endian order stores `ff fe fe ff`. The bytes happen to be a
palindrome. This one test would pass even with both readers using the
wrong order. The Uint16 write of the same input stores `ff fe` and
reads back as 65,279 in the original order or 65,534 in the opposite
order.

[Two translated rules](../../examples/javascript/raw_bytes.hthr)
compute the byte list and interpret it. [The source reader](../../scripts/ecma-import/raw_model.py)
follows each binding, including the variables introduced separately in
the branches. It checks the order of each reversal, the bit width and
rounding mode of each floating operation, the signed case and the two
return kinds. [A second reader](../../scripts/ecma-import/raw_tree.py)
checks the ESMeta trees, including the operands of the indirect call
and fifteen fragments the extractor left as prose.

To find out who calls `ToUint16`, follow the local variable
`_conversionOperation_`. The name comes from the row for the element
type. The planner visits all nine targets and counts the call site
once. The three floating rows return before the lookup.

```sh
python3 scripts/ecma-import/translate.py --uses ToUint16
# With ESMETA_HOME set as in the design guide
python3 scripts/ecma-import/compare-esmeta.py "$ESMETA_HOME/logs/extract" --plan NumericToRawBytes
target/release/heather check examples/javascript/array_raw.hthr
```

Three separate arguments connect this calculation to the value theorem.

1. [Words and bytes](../../examples/javascript/byte_words.hthr) are
   inverse representations at any width, including zero. The length
   premise of `write_unpack` matters. An extra byte could be lost
   by packing a value into a word of the requested width. Reversing a
   list and switching the order leaves the reading unchanged.
2. [Integer writes](../../examples/javascript/raw_fixed.hthr) use the
   integer that came out of the conversion. It fits the declared width
   and signedness, so the decoder recovers it exactly. The
   [clamped case](../../examples/javascript/raw_clamp.hthr) uses the
   same argument after proving its result is a byte. The correct
   numeric kind makes each call return normally. A BigInt in a Number
   row or the reverse fails the writer's domain check.
3. [Floating writes](../../examples/javascript/ieee_inverse.hthr)
   preserve the sign of zero and distinguish both infinities. The model
   represents one Number NaN. Each format may choose either sign and
   any nonzero NaN payload that fits. We hold those choices fixed.
   Reading accepts every payload. Reading then rewriting an arbitrary
   word recovers all its bits except that a NaN acquires the chosen
   representation. Writing then reading a floating value always
   recovers the value at the stored precision.

[ArrayElement::roundtrip](../../examples/javascript/raw_roundtrip.hthr)
joins these results for every Number, BigInt, byte order and policy.
It proves that the write succeeds, the byte count is exactly right and
the read equals the projection. [ArrayTrial::unique_bytes](../../examples/javascript/array_raw.hthr)
applies this to all twelve readings. Even if we independently choose
an order for each lane, the unique string at both minima stays the same.
This proof covers isolated byte lists. The earlier unaligned DataView
test additionally exercises addressing and the preservation of neighboring
bytes.

## Recovering the original memory image

Take two lists of the exact width required by the same element type.
Choose the byte order independently for each read.
[ArrayElement::equal_readings](../../examples/javascript/raw_collisions.hthr)
proves that they have the same reading if and only if one of these
conditions holds.

* The bytes match after putting both in little endian order.
* Both represent NaNs.

Here equality is identity of specification values, corresponding to
`Object.is` on Numbers and BigInts. In particular it distinguishes
the signs of zero. [Rewriting the reading](../../examples/javascript/raw_rewrite.hthr)
recovers the original bytes for every other value. The
[integer proof](../../examples/javascript/raw_restore.hthr) includes
clamped bytes. The [float proof](../../examples/javascript/raw_float_restore.hthr)
relies on widening followed by narrowing being exact, so it also
covers subnormals and infinities.

The [DataView probe](../../scripts/ecma-import/endian-cases.js) checks
every 16-bit word at an unaligned offset. It compares the two reads,
rewrites the value, and observes the resulting bits. The
[driver](../../scripts/ecma-import/endian_probes.py) checks the
complete sets of matches. Reading either signed or unsigned integers
gives 256 matches, one for each repeated byte. Binary16 gives 312,
including 56 non-palindromes. For example, `7c fd` and `fd 7c`
are both NaNs.

The 2,046 binary16 NaN inputs also show why the choice of payload
belongs at the boundary of the model. In one run the number of
distinct NaN encodings written back was 1,025 on Node 24, 1,024 on
Node 26, two on Chromium 156 and one each on Firefox 153 and
QuickJS `f0fd61a8`. These counts are observations of this particular
program. The driver accepts any NaN encoding for a NaN result.
ECMA-262 allows an implementation to distinguish NaNs internally.
One policy for the model's single NaN does not predict all such
implementation-specific byte traces. The theorem above holds for
every policy.

```sh
target/release/heather check examples/javascript/raw_collisions.hthr
python3 scripts/ecma-import/compare-elements.py --engine node --byte-orders
python3 scripts/ecma-import/test.py -k ByteOrderTests
```

## How many words hide a byte-order error?

Read one fixed memory image as a float in both byte orders. Count a
match when the two readings agree under `Object.is`. The
[three theorems](../../examples/javascript/endian_ieee.hthr) give
exact counts over all byte lists of the indicated lengths.

| Reading | Palindromes | Extra NaN patterns | Total |
|---|---:|---:|---:|
| Float16 | 256 | 56 | 312 |
| Float32 | 65,536 | 65,280 | 130,816 |
| Float64 | 4,294,967,296 | 4,398,044,413,952 | 4,402,339,381,248 |

Split the bytes into [two equal halves](../../examples/javascript/endian_chunks.hthr).
Read each half from the outside towards the middle as an unsigned
integer. A reversal exchanges the two integers. Equal integers give
the palindromes. Otherwise, by the collision theorem, both readings
must be NaNs.

The high half of a NaN starts with a sign and all exponent bits set.
For binary16 the [eight possible first bytes](../../examples/javascript/endian_half.hthr)
are `7c` through `7f` and `fc` through `ff`. With both halves in
this set, each half supplies a nonzero fraction in the other reading.
This rules out infinity in both directions. [The same reasoning](../../examples/javascript/endian_read.hthr)
works at the other two widths.

If a half contains `n` bits and the exponent occupies `e` bits, there
are `d = 2^(n − e)` possible high halves of a NaN. The exact count
is `2^n + d × (d − 1)`. [The enumeration](../../examples/javascript/endian_table.hthr)
starts with the palindromes, then takes each qualifying prefix in
ascending order and pairs it with every other qualifying prefix.
[The proof](../../examples/javascript/endian_count.hthr) maps an index
to bytes and back again, and maps every matching byte sequence back
to its unique index.

[The lookup tool](../../scripts/ecma-import/endian_examples.py)
follows this numbering. Python's IEEE codecs independently decide
whether a given input has an index. For example, the first
non-palindrome for binary16 has index 256 and bytes `7c 7d`.

```sh
target/release/heather check examples/javascript/endian_ieee.hthr
python3 scripts/ecma-import/endian_examples.py 16 --index 256
python3 scripts/ecma-import/endian_examples.py 64 --bytes "ff ff ff ff fe ff ff ff"
python3 scripts/ecma-import/compare-elements.py --engine node --byte-orders --wide
```

The [wide probe](../../scripts/ecma-import/wideorder-cases.js)
tested all 130,816 predicted Float32 matches. For Float64 it
sampled one non-palindrome per possible NaN prefix and one palindrome
per sign and exponent, 2,101,248 words in all. Each also got a control
with different readings. It checked signed and unsigned integer
accesses on the same bytes. Node 24, Node 26, Chromium 156, Firefox 153,
SpiderMonkey 128 and both QuickJS builds agreed on all cases.
The proof is what excludes additional matches among untested words.
