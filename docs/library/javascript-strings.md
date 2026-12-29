# JavaScript strings at a Web IDL boundary

These two keys are distinct in a JavaScript `Map`. Why do they name the
same parameter?

```js
const p = new URLSearchParams();
p.append("\uD800", "first");
p.append("\uFFFD", "second");
p.getAll("\uFFFD");                 // ["first", "second"]
```

[URLSearchParams](https://url.spec.whatwg.org/#interface-urlsearchparams)
takes names of type `USVString`. The first key contains a lone leading
surrogate. Conversion replaces it with U+FFFD, which is already the only
character in the second key. The proof here covers the conversion of the
keys. It requires no assumptions about parsing URLs.

## How many keys collapse to this one?

Exactly **2,049**. [`Replacement::exhaustive`](../../examples/javascript/replacement.hthr)
says that any JavaScript string converts to the one-character replacement
string if and only if it occurs in `input`, indexed by `Fin(2049)`.
`Replacement::unique` proves that two indices for the same input must be
equal. Entries 0 through 2,047 are the single units 0xD800 through 0xDFFF.
The last entry is 0xFFFD.

The important step is ruling out *every longer input*. The conversion
preserves length in 16-bit units. A valid surrogate pair becomes one
scalar, but writing that scalar back to JavaScript takes two units.
An unpaired surrogate becomes a single unit. So the inverse image of
this one-unit string contains only one-unit strings. No enumeration of
possible input lengths is needed.

## Follow the translation

From a checkout with a built Heather CLI, run

```sh
scripts/ecma-import/translate.py --show CodePointAt
scripts/ecma-import/translate.py --uses CodePointAt
scripts/ecma-import/translate.py --show String.prototype.toWellFormed
scripts/ecma-import/web_strings.py
target/release/heather check examples/javascript/replacement.hthr
```

The [rule index](../../examples/javascript/README.md) links each ECMAScript
algorithm to its source, translated definitions and callers. The separate
[projection](../../examples/javascript/web-strings.json) records the three
source revisions, file digests, line ranges and extracted facts used by
[the string reader](../../scripts/ecma-import/usv_reader.py). Given the
original files from those revisions, recheck both inputs with

```sh
scripts/ecma-import/translate.py --check --source path/to/spec.html
scripts/ecma-import/web_strings.py --ecma path/to/spec.html \
  --infra path/to/infra.bs --webidl path/to/webidl.bs
```

The second command compares the source prose and its projection before
checking generated files. With no paths it checks the pinned projection
and generated files offline. A source change needs review. The readers
recognize specific sentence forms and reject unrecognized edits.
Kernel checking establishes the theorems about the generated definitions.
Whether each translation captures the intent of its source remains a
separate review question.

### One scan, three kinds of data

| Representation | What it can express |
| --- | --- |
| `JSString` | Fewer than 2⁵³ UTF-16 code units, including unpaired surrogates |
| `JSCodePoint` | Any number from 0 through 0x10FFFF, including surrogate code points |
| `Char` | A Unicode scalar value, excluding the entire surrogate range |

The [generated reader](../../examples/javascript/code_points.hthr) inspects a
unit and its immediate successor. The result contains a code point, a
width and a flag for an unpaired surrogate. `at_index` takes a proof of
an in-bounds index. Starting at the second unit of a pair reads a lone
trailing surrogate. [`indexed` and `advance`](../../examples/javascript/cursor.hthr)
relate that indexed operation to the suffix at the cursor and bound the
next cursor. The recursive implementation consumes a list one unit at a
time and skips the next unit after a width-two result. The
[one- and two-unit induction rule](../../examples/javascript/reading.hthr)
lets proofs follow the spec's cursor instead of reasoning about that flag.

- [`round_trip`](../../examples/javascript/code_point_laws.hthr) proves
  that encoding the scanned points recovers *every* string, including
  malformed ones. `CodePointsToString` takes evidence that the encoded
  result fits in a JavaScript string.
- [`reverse` and `fuse`](../../examples/javascript/scalars.hthr) explain
  the other direction. It works on lists of scalars. Two separately
  supplied code points 0xD800 and 0xDC00 encode next to each other and
  decode as a single 0x10000.
- [`length` and `criterion`](../../examples/javascript/repair_laws.hthr)
  give the length invariant and characterize well-formed input by the
  absence of surrogate code points in its scan.

## Two ways to repair a string

ECMAScript copies each paired or ordinary unit and replaces unpaired
units. [Infra](../../examples/javascript/infra.hthr) instead converts
the scanned code points to scalars, replacing each surrogate code point.
[`Infra::agrees`](../../examples/javascript/infra_laws.hthr) proves that
encoding this second result gives the first, for every input. They share
the scanner and encoder. A [regression test](../../scripts/ecma-import/test.py)
changes only the ECMAScript replacement to `?`. The length proof still
checks and agreement with Infra fails.

Every repaired string is well formed, so repairing twice has the same
effect as repairing once. An input is unchanged exactly when it is well
formed. The [Web IDL bridge](../../examples/javascript/web_string_laws.hthr)
uses those results for the subset of scalar strings representable in
JavaScript. `WebIDL::same` characterizes collisions by equality after
repair. No case folding or Unicode normalization is involved.

### Can we repair chunks independently?

[`UTF16::chunks`](../../examples/javascript/chunks.hthr) gives an exact
test for arbitrary lists of code units. Separate repair agrees with
repair after concatenation **if and only if** a surrogate pair does
not cross the boundary. Empty chunks work too.

```js
const left = "\uD83D", right = "\uDE80";
(left + right).toWellFormed();               // "🚀"
left.toWellFormed() + right.toWellFormed();  // "\uFFFD\uFFFD"
```

An incremental implementation can keep the final leading surrogate
pending until the next chunk or end of input.

## The changing receiver check

In ECMAScript 2025 the `RequireObjectCoercible` table returns the
original argument on success. In 2026 the operation returns `~unused~`
and each method keeps the original receiver. The
[edition review](../../scripts/ecma-import/review.py) checks the eight
old table rows and the use of the old result. It generates
`is_well_formed_2025_agrees` and `to_well_formed_2025_agrees`.
Both compare the complete computation with the new methods, including
exceptions and final state.

There is a real difference when comparing with Web IDL. `WebIDL::exact`
compares conversion to `USVString` followed by a return to JavaScript
with `String.prototype.toWellFormed.call(value)`. They agree exactly
when the receiver is neither `null` nor `undefined`. For those two
values, the method throws and Web IDL normally converts to `"null"` or
`"undefined"`. The separate legacy flag on `DOMString` can map `null`
to the empty string. `USVString` uses ordinary conversion.

The statement includes Symbols and objects whose conversion runs user
code or throws. Both sides use the same abstract host operations, initial
state and Number formatter. The theorem does not establish the correctness
of a host implementation or of decimal printing.
