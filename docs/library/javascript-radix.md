# How long can a BigInt spelling be?

A JavaScript BigInt can denote any integer. A String has at most
`2^53 − 1` UTF-16 code units. This makes a difference even at radix ten.
The [release model](../../examples/javascript/bigint_text.hthr) separates
the prescribed code units from the question of whether a String can
hold them. Every successful decimal result reads back to the original
BigInt through the [imported grammar](../../examples/javascript/numeric_grammar.hthr).
Reading those same digits as a Number has a [different guarantee](javascript-decimal.md).

```js
const x = 2n ** 63n
x.toString(16)                    // "8000000000000000"
BigInt(x.toString()) === x        // true
BigInt.prototype.toString.call(Object(35n), 36.9)  // "z"
```

| Question | Checked result | Proof |
|---|---|---|
| Do the digits yield the input? | Yes, using the same positional value as the Number and BigInt scanners. | [`JSRadix::read`](../../examples/javascript/radix_laws.hthr) |
| Is there a shorter spelling? | Every nonempty list of valid digits with the same value is at least as long. Equality of lengths forces identical digits. | [`shortest` and `unique`](../../examples/javascript/radix_unique.hthr) |
| Can two integers print alike? | No, for a fixed radix and a representable result. | [`collision_free`](../../examples/javascript/radix_code.hthr) |
| When is a radix accepted? | After conversion to Number, precisely the finite interval `[2, 37)`. The omitted or `undefined` argument takes a separate path. | [`allowed` and `bucket`](../../examples/javascript/radix_range.hthr) |
| Does the draft change the result? | Both versions agree for all receivers, radix arguments, callbacks and initial states in the model. | [`Draft::bigint_to_string_agrees`](../../examples/javascript/draft_radix_laws.hthr) |

## How many digits fit?

Let `L = 2^53 − 1` and `2 ≤ r ≤ 36`. A nonnegative value fits just
when it is less than `r^L`. For a negative value the magnitude must be
less than `r^(L−1)`. The extra unit goes to the minus sign.

The [capacity proof](../../examples/javascript/radix_capacity.hthr)
uses a more general fact. Given a positive budget of `k` digits, the
spelling of `n` fits exactly when `n < r^k`. The base case includes
zero, spelled with one digit. In the inductive step the low digit is
`n % r` and the remaining digits represent `n / r`. This quotient is
strictly smaller whenever a further digit is required. The proof
counts the sign separately and specializes the bound to the String type
only at the end. No test has to allocate such a String.

[ECMA-262](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L2815-L2831)
gives the numeric operation an unconditional String result. The importer
also checks the [String bound](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L1242)
and the [unbounded BigInt domain](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L2485).
`JSRadix::no_total` rules out any total String-valued implementation
matching the specified units on all integers. In the model,
`JSBigInt::render` always returns those units. `JSBigInt::to_string`
returns `Some(s)` exactly when `s` contains them. `None` records a gap
in the result type. It carries no JavaScript exception. Resource limits
of particular engines can be much smaller.

## From prose to a spelling

The [source reader](../../scripts/ecma-import/radix_model.py) checks the
recursive call on the negated integer, the unchanged radix and the
concatenated sign. It compiles this recursion to a single sign case.
[The sign equations](../../examples/javascript/radix_method.hthr)
recover the original recursion. The description specifies positional
notation, the first `r` code units of
`0123456789abcdefghijklmnopqrstuvwxyz`, and the absence of leading
zeroes for nonzero inputs. The emitter uses two consecutive ranges
of code units. The [digit proof](../../examples/javascript/radix_code.hthr)
checks their values after conversion to 16 bits and proves the first
digit strictly exceeds U+0030 for every positive magnitude.

The division loop is a constructive choice for the prose. The
[independent ESMeta reader](../../scripts/ecma-import/radix_tree.py)
recognizes the guard, sign, negation and recursive call. ESMeta leaves
the final positional instruction as unparsed text. The reader checks
that text in full. The no-leading-zero proof, reconstruction of the
input and minimality justify the choice of loop. The single `0` for
zero agrees with [Heather's decimal renderer](../../lib/std/text/decimal.hthr).

[`JSRadix::roundtrip`](../../examples/javascript/radix_parser.hthr) proves

```text
JSBigInt::to_string(z, decimal) = Some(s)  →  s.to_bigint() = Some(z)
```

The parser scans the actual generated units. A minus enters the sign
state, a zero on its own has a special accepting state, and every other
magnitude starts with a nonzero digit. Each further digit contributes
one [scanner action](../../examples/javascript/radix_reversal.hthr).
The accumulator holds digits least significant first, exactly the order
needed for the mathematical value proof. A base-16 result such as
`"ff"` has no prefix and need not parse as a BigInt.

## Order of effects

The method checks `ThisBigIntValue` before inspecting the radix.
[`JSRadix::boxed`](../../examples/javascript/radix_receiver.hthr)
proves that reading a BigInt slot is equivalent to passing its contents
by value, even if a radix hook can change the heap. A missing slot
raises `TypeError` immediately. An exception from numeric conversion
propagates together with the state it reached.

```js
let reads = 0
const radix = { valueOf() { ++reads; return 16.75 } }
const print = BigInt.prototype.toString
try { print.call({}, radix) } catch (e) { console.log(e.name, reads) }
// TypeError 0
console.log(print.call(Object(255n), radix), reads)
// ff 1
```

The release uses `ToIntegerOrInfinity`, then tests the integer against
both inclusive endpoints. The [later draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html)
uses `SnapToInteger` with `~truncate~`, minimum 2 and maximum 36.
The [draft reader](../../scripts/ecma-import/radix_draft.py)
also translates `~reject~` and independently optional limits.
[`Snap::domain`](../../examples/javascript/snap_laws.hthr) characterizes
success and the resulting integer for either mode. Its result carries
the bounds, so a caller can use it as a radix directly.

The versions handle NaN differently. The release first produces zero,
which is out of range. The draft rejects NaN immediately. Both allocate
a `RangeError` in the state left by `ToNumber`. The
[comparison proof](../../examples/javascript/draft_radix_laws.hthr)
includes failures, allocation, the default radix and the exact final
state. [The edition reviewer](../../scripts/ecma-import/review.py)
reads the helper from the candidate source too.

## Which property does a BigInt select?

```js
const a = ["zero", "one"]
a[1n] === a[1]  // true
a.at(1n)        // TypeError
```

[`DecimalKey::alias_iff`](../../examples/javascript/radix_index.hthr)
compares the resulting keys, so the statement still distinguishes
different properties that happen to store equal values. For a
nonnegative safe integer Number `k` and any BigInt `z` whose decimal
text fits, the same key is selected exactly when `z` represents `k`.
The proof uses [agreement with standard decimal](../../examples/javascript/radix_decimal.hthr)
and the checked [Number spelling for indices](javascript-arrays.md#which-strings-can-be-read).
The specialization `DecimalKey::with_bigints` supplies both formatters
on these domains. The existing total `DecimalFormat` parameter retains
its caller's choices elsewhere.

`DecimalKey::at_bigint` explains the second line. After successfully
reading and converting the length, `Array.prototype.at` attempts to
convert the index to Number and throws a `TypeError`. This holds at
length zero too. A throwing length getter can preempt that exception.

## An extra zero at a machine-word boundary

```js
const v = 2n ** 63n
console.log(v.toString(16), (-v).toString(16))
```

QuickJS 2025-04-26 printed `08000000000000000` and `-8000000000000000`.
The magnitude in the first result is one digit too long.
[`RadixTrial::high_bit`](../../examples/javascript/radix_examples.hthr)
proves that `2^(3+4k)` has a hexadecimal magnitude consisting of `8` and
exactly `k` zeroes. For `k = 15` the check takes just the first unit to
refute the longer answer. At `k = 31` the same build added a zero
for both signs.

All differences in this sample were a single extra zero before the
magnitude. The table counts inputs, splitting positive and negative
values into separate cases.

| Radix | 2 | 4 | 8 | 16 | 32 | Other bases | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| QuickJS 2025-04-26 disagreements | 35 | 35 | 6 | 35 | 2 | 0 | 113 |

## Reproduce the checks

```sh
scripts/ecma-import/translate.py --show BigInt::toString
scripts/ecma-import/draft.py
scripts/ecma-import/compare-radix.py --engine node --replay
scripts/ecma-import/shell_tests.py --group bigint-format --engine node /path/to/test262
target/release/heather wire --only JSRadix::roundtrip examples/javascript/radix_parser.hthr -o target/decimal.k1
target/release/heather replay target/decimal.k1
```

The [fixture](../../scripts/ecma-import/radix-cases.js) constructs each
integer from a small expression and checks it against an independent
decimal input. The [case generator](../../scripts/ecma-import/radix_probes.py)
covers all single digits with both applicable signs, predecessors and
successors of powers, and values at machine-word boundaries through
4,100 bits. The check uses the UTF-16 units in each returned String.
It preserves leading zeroes, letter case and signs. Python proposes
a result with repeated division. Heather checks each proposal using
[positional identities](../../examples/javascript/radix_boundaries.hthr).
It also checks an inequality for every distinct conflicting result.
A repeated run of identical units can be represented as a list
repetition without constructing a thousands-digit numeral in the proof.

Node.js 24 and 26, SpiderMonkey 128, [upstream QuickJS](https://github.com/bellard/quickjs/commit/f0fd61a8dcbd85ab6cacd6fb48bef919c0bb6930),
Chromium 156 and Firefox 153 each matched all 2,651 observations.
QuickJS 2025-04-26 matched 2,538. The comparison exits unsuccessfully
on any difference, even one listed here. Both Rust checkers and Lean
accepted the 7,706 entries with no axioms or unfinished declarations.

The [Test262 group](../../scripts/ecma-import/shell_tests.py) pins
the [13 files for this method](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/BigInt/prototype/toString).
All five shells passed all 26 runs each, including QuickJS 2025-04-26.
The larger input sizes in the comparison above exercise word boundaries
that the conformance tests miss.
