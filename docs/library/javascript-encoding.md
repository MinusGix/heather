# What can a UTF-8 encoder tell apart?

Take two JavaScript strings `x` and `y`. Suppose we can prepend and
append arbitrary strings before calling `new TextEncoder().encode`.
**One experiment detects every difference that any such experiment
could detect.** Put one high surrogate on the left and one low
surrogate on the right.

```js
const encode = s => new TextEncoder().encode(s)
const probe = s => encode("\uD800" + s + "\uDC00")
```

Compare byte contents. Each call returns a fresh array.

| `s` | `encode(s)` in hex | `probe(s)` in hex |
|---|---|---|
| `""` | empty | `F0 90 80 80` |
| `"\uD800"` | `EF BF BD` | `EF BF BD F0 90 80 80` |
| `"\uDC00"` | `EF BF BD` | `F0 90 80 80 EF BF BD` |
| `"\uFFFD"` | `EF BF BD` | `EF BF BD EF BF BD EF BF BD` |

Here is the exact criterion. A fixed prefix `p` and suffix `q` work
for **every** pair of inputs if and only if `p` ends with a high
surrogate and `q` starts with a low one. The theorem
[`Encoding::sufficient_iff`](../../examples/javascript/encoder_context.hthr)
quantifies over finite lists of UTF-16 code units. It applies to calls
where the concatenations fit and allocation succeeds. The observation
is the sequence of bytes. A program that reads the original string by
index can make other distinctions.

## How the single experiment works

[Web IDL converts a string to scalar values](javascript-strings.md).
An unpaired surrogate becomes U+FFFD. A surrogate at an edge of the
input can find its partner in a neighbour. A surrogate strictly inside
has both neighbours already.

[`UTF16::extend`](../../examples/javascript/guarded_strings.hthr) constructs
the result of any experiment from the repaired result of the short
experiment. First replace the low surrogate on the right by the desired
suffix. If the low surrogate survived, it paired with the preceding
unit. Repair that unit with the new suffix. Otherwise discard the
replacement character and append the repaired suffix. Do the same on
the left. The order handles even the empty input, where the two test
units paired with each other.

The converse has concrete witnesses. If `p` lacks the required ending,
a lone low surrogate and U+FFFD give the same bytes in that experiment.
Adding a high surrogate on the left separates them. If `q` lacks the
required start, use a lone high surrogate and U+FFFD. The proof works
with any high and low surrogate values.

[`Encoding::equal`](../../examples/javascript/encoder_context.hthr)
connects the argument to bytes. Two encodings have the same bytes
exactly when `toWellFormed` gives the same code units. In particular,
the [2,049 strings yielding a single replacement character](javascript-strings.md#how-many-keys-collapse-to-this-one)
all encode as `EF BF BD`. The test above distinguishes all of them.

There is a sharp limit to what even *all* these tests recover.
[`distinguishes_iff`](../../examples/javascript/encoding_separation.hthr)
proves that they distinguish all inputs of a given length exactly for
lengths zero and one. For one unit the middle of the repaired three
units is always the original. For every greater length, take two strings
starting with `"\uD800\uD800"` and `"\uFFFD\uD800"` followed by the same
remaining units. The first high surrogate cannot pair in any context.
Replacing it by U+FFFD is undetectable.

## A buffer can have room and still stop

```js
const s = "A\u{1F680}\uD800"
const memory = new Uint8Array(7).fill(0xa5)
const { read, written } = new TextEncoder().encodeInto(s, memory)
```

The rocket occupies two code units and four bytes. The last unit
repairs to U+FFFD and requires three more bytes. With seven bytes of
room, `read` is 3 and `written` is 5. The last two bytes remain `A5 A5`.

| Available bytes | `read` | `written` | Bytes placed in the view |
|---|---|---|---|
| 0 | 0 | 0 | empty |
| 1 through 4 | 1 | 1 | `41` |
| 5 through 7 | 3 | 5 | `41 F0 9F 9A 80` |
| 8 or more | 4 | 8 | `41 F0 9F 9A 80 EF BF BD` |

- [`exact` and `view`](../../examples/javascript/encode_into_laws.hthr)
  prove that the largest whole prefix that fits was written, the
  destination length is preserved and the rest of the view is unchanged.
- [`resume` and `grow`](../../examples/javascript/encode_resume.hthr)
  prove that we can continue with `s.slice(read)`. Reuse the spare room
  starting at `written`. Growing the buffer and resuming gives exactly
  the bytes and counts of starting once with the larger buffer.
  A short write leaves at most three spare bytes.
- [`length`, `minimum` and `split_cost`](../../examples/javascript/encode_length.hthr)
  give sharp allocation bounds. Start with three bytes per code unit.
  Subtract two for each ASCII unit, one for each unit in U+0080 through
  U+07FF and two for each surrogate pair. Repeating U+0800 shows that
  no smaller capacity suffices for all strings of the given length.
  Encoding chunks independently costs exactly two extra bytes for a
  cut through a pair. Every other cut preserves the byte sequence.

The model begins after argument conversion. A list of bytes represents
the attached destination view with stable bounds and no concurrent writes.
It omits branding, allocation failure, resizing, shared-memory interleavings
and object identity. The count is a natural number. [`counters`](../../examples/javascript/encode_length.hthr)
proves that both counts fit in the result dictionary's `unsigned long long`
fields for every source within ECMAScript's string length limit.

## Follow a rule through the importer

[`text-encoder.json`](../../examples/javascript/text-encoder.json)
records the hashes, line ranges, steps and constants selected from
[Encoding](https://github.com/whatwg/encoding/blob/12e5ae955f719d0cbb597547af9e1c68b28db923/encoding.bs#L2323-L2365)
and Infra. The [reader](../../scripts/ecma-import/encoding_reader.py)
matches each ordered list by the address of every step including nested
steps. Changing a comparison, moving an `otherwise` or adding a case
requires review. The [generator](../../scripts/ecma-import/text_encoder.py)
checks that the numeric ranges are contiguous and cover the full domain.
They drive the cutoffs, byte counts and offsets in
[`byte_encoder.hthr`](../../examples/javascript/byte_encoder.hthr).
The source's capacity comparison, break, copy and count updates map to
[`encode_into.hthr`](../../examples/javascript/encode_into.hthr).
The end of a finite list realizes end-of-queue. The UTF-8 handler
succeeds on each scalar. These choices of representation and the mapping
from prose to operations remain reviewable human decisions.

For instance, changing the four-byte offset from `0xf0` to `0xf1`
leaves the generated code well typed. The proof of agreement with
Heather's existing [UTF-8 encoder](../../lib/std/text/utf8.hthr) fails.
The [mutation tests](../../scripts/ecma-import/test.py) also change a
capacity boundary, the count for a supplementary character and the
preservation of the destination suffix.

There are two separate checks on the bytes.

1. [`same`](../../examples/javascript/byte_laws.hthr) relates the
   generated addition and mask operations to `Utf8::encode_chars`.
   This proof needs only the encoder part of the library.
2. [`positional`](../../examples/javascript/byte_values.hthr) expresses
   the bytes in ordinary arithmetic.
   [`recover`](../../examples/javascript/byte_inverse.hthr) reconstructs
   each emitted scalar and the untouched tail. This proves injectivity
   independently of the library decoder. The recovery lemma assumes a
   complete encoding at the front. It does not specify malformed input.

## Reproduce the checks

With the [release CLI built](javascript-design.md#try-it), run

```sh
scripts/ecma-import/text_encoder.py
target/release/heather check examples/javascript/encode_length.hthr
target/release/heather check examples/javascript/encoding_separation.hthr
target/release/heather wire examples/javascript/byte_laws.hthr --only Encoding::same -o target/utf8-agreement.k1
target/release/heather replay --arena target/utf8-agreement.k1
target/release/heather replay target/utf8-agreement.k1
scripts/ecma-import/compare-encoding.py --engine node --replay
```

To verify the source extraction as well, supply both pinned files via
`--encoding path/to/encoding.bs --infra path/to/infra.bs` to
`text_encoder.py`. Without those files it uses the checked-in projection.
[Instructions for adding browsers](javascript-strings.md#compare-real-strings)
also work for `compare-encoding.py`.

The [probe](../../scripts/ecma-import/encoding-cases.js) fills a view
with `0xa5` and checks the two bytes outside its bounds. The observations
include the entire view, both counts and the unbounded encoding.
Across 114 inputs it tries every capacity from zero to one more than
the full byte length. Node 24.22.3, Node 26.15.1, Chromium 156.0.8078.79
and Firefox 153.5.1 agreed on all 898 observations each. Python proposes
a result and small base-64 decompositions. Heather checks the
[certificates](../../examples/javascript/encoding_observations.hthr)
against the model, including the scan of the original UTF-16 units.
No engine or Python predictor is an axiom.
