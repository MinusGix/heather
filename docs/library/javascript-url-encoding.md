# What survives URL serialization?

```js
const raw = new URL("data:space    ?test");
const escaped = new URL("data:space   %20?test");
const samePath = raw.pathname === escaped.pathname;
raw.searchParams.delete("test");

const a = new URLSearchParams([["x", " "]]);
const b = new URLSearchParams([["x", "+"]]);
console.log(a.toString(), b.toString()); // x=+ x=%2B
```

The URL Standard predicts `samePath` is true. The last raw space
turns into `%20` when the next character is `?` or `#`. The original
`%20` stays exactly as written. Those two inputs differ in the number
of validation errors, which JavaScript's `pathname` does not expose.

A query written by `URLSearchParams` has a stronger guarantee.
**Its exact string determines the whole ordered list of names and
values**, including repeated names, repeated entries, and empty
strings. This applies to the scalar strings in the list. The original
JavaScript arguments may already have lost information during
[Web IDL conversion](javascript-strings.md).

## Four statements to try

| Theorem | What it says |
| --- | --- |
| [`Opaque::collision_query` and `collision_fragment`](../../examples/javascript/opaque_collisions.hthr) | After `space`, replacing the last of any positive number of spaces by `%20` before the delimiter preserves the path, destination state and remaining input. It removes exactly one validation error. |
| [`SearchParams::serialized_iff`](../../examples/javascript/form_laws.hthr) | Two sequences of rows have equal serializations exactly when they are equal. In particular the empty list gives `""`, and a single pair of empty strings gives `"="`. |
| [`SearchParams::query_iff` and `cleared`](../../examples/javascript/url_associated.hthr) | After synchronization, equality of queries is equivalent to equality of the lists, regardless of the previous URLs. A query is null exactly when the list is empty. |
| [`SearchParams::after_sort`](../../examples/javascript/url_associated.hthr) | Equality of synchronized queries after stable sorting captures exactly what any finite [detached list program](javascript-url.md) can observe. |

To see the last distinction, start with `a=1&b=2` and `b=2&a=1`.
The unsorted stringifier separates them immediately. The detached
programs have reads by name and size, and updates including sort.
They have no enumeration or stringification. No such program can
tell these lists apart, even by changing them and then reading again.
Sorting first gives `a=1&b=2` for each. In contrast, reversing two
distinct values under **one** name changes `getAll` and survives
stable sorting.

### Why no collisions in the form writer?

1. [`URLBytes::front`](../../examples/javascript/percent_laws.hthr)
   proves that reading one encoded byte recovers the byte and the
   untouched suffix. This includes the plus convention, the literal
   set and the two uppercase hex digits of a percent triplet.
2. `split` extends that result to fields terminated by a raw `=`,
   a raw `&` or the end. An escaped separator is ordinary data. The
   reader only needs a left inverse on these outputs. It makes no
   claims about parsing malformed external strings.
3. The [UTF-8 inverse](../../examples/javascript/byte_inverse.hthr)
   recovers the scalar strings. `split_row` separates each name and
   value. Induction on the remaining rows recovers the whole list.
   Both writers [emit printable ASCII](../../examples/javascript/percent_ascii.hthr)
   even though their outputs are represented as lists of natural numbers.

## From standards to Heather

The checked-in [projection](../../examples/javascript/opaque-path.json)
records source hashes, ranges and extracted constants. To reproduce it
from the original files, use the linked revisions of
[URL](https://github.com/whatwg/url/blob/a08ef586d5425254f5555838ab91ef80445b5843/url.bs),
[Infra](https://github.com/whatwg/infra/blob/c2d734035beca82816ad108e94051b6b2047c539/infra.bs)
and [Encoding](https://github.com/whatwg/encoding/blob/12e5ae955f719d0cbb597547af9e1c68b28db923/encoding.bs).
From the repository root with a built Heather CLI, the first command
checks the projection offline. The second also checks the original inputs.

```sh
scripts/ecma-import/opaque_model.py
scripts/ecma-import/opaque_model.py --url /path/to/url.bs --infra /path/to/infra.bs --encoding /path/to/encoding.bs
target/release/heather check examples/javascript/opaque_collisions.hthr
target/release/heather check examples/javascript/url_associated.hthr
target/release/heather wire --only SearchParams::after_sort examples/javascript/url_associated.hthr -o target/query.k1
target/release/heather replay target/query.k1
```

The [set reader](../../scripts/ecma-import/url_sets.py) follows the
[percent-encode definitions](https://github.com/whatwg/url/blob/a08ef586d5425254f5555838ab91ef80445b5843/url.bs#L472-L515)
from C0 control through query, path, userinfo and component to form.
It checks ASCII intervals and their labels, computes the complement
and checks it against the standard's separate exception list.
The [algorithm reader](../../scripts/ecma-import/opaque_reader.py)
checks ordered, nested steps. The [emitter](../../scripts/ecma-import/opaque_model.py)
specializes the default UTF-8 path using the
[verified encoder](javascript-encoding.md). Its byte rules and control
flow remain reviewable translation choices. The importer tests change
those choices one at a time and check that each altered program still
type-checks but fails a specific law.

The [opaque path state](../../examples/javascript/opaque_path.hthr)
starts with scalar input **after** URL preprocessing, at the point
where the parser has selected this state. It counts validation errors
and hands off the unconsumed suffix after the first delimiter. The
[form writer](../../examples/javascript/url_form.hthr) starts with
converted rows. Synchronization updates only the query of an attached
opaque URL. Scheme selection, general URL parsing, decoding a query
into rows and non-UTF-8 output encodings are outside this proof.

## Two separate engine comparisons

```sh
scripts/ecma-import/compare-form.py --engine node --replay
scripts/ecma-import/compare-opaque.py --engine node --replay
```

Add `--chromium /path/to/chromium --firefox /path/to/firefox` to include
browsers with the [same driver as the WPT run](javascript-url.md#comparing-browsers-to-web-platform-tests).
No network or engine is required by the importer. The optional runners
ask Heather to check each distinct observation. They exit unsuccessfully
on disagreement and save the checked equations in `target/ecma`.

* [Form cases](../../scripts/ecma-import/form_probes.py) use raw UTF-16
  words, append each pair, then stringify. They include every ASCII
  character, lone surrogates, valid pairs, repeated rows and embedded
  separators. The certificates reuse the [TextEncoder](javascript-encoding.md)
  byte decomposition. The independent Python prediction uses
  `quote_plus` with `*` left intact and `~` escaped.
* [Opaque cases](../../scripts/ecma-import/opaque_probes.py) read
  `pathname` twice on `data:` inputs, first on construction and again
  after deleting `test`. [The equation](../../examples/javascript/opaque_observations.hthr)
  quantifies over **every** decoded parameter list, initial query,
  fragment and deletion name. Predicting the path requires no assumption
  about the query decoder. The inputs include the two
  [WPT examples](javascript-url.md#comparing-browsers-to-web-platform-tests)
  and controls with valid and malformed escapes, control characters,
  non-ASCII text and different delimiters.

| Engine | Form matches | Both pathname reads match |
| --- | ---: | ---: |
| Node 24.22.3 | 249/249 | 56/56 |
| Node 26.15.1 | 249/249 | 56/56 |
| Chromium 156.0.8078.79 | 249/249 | 18/56 |
| Firefox 153.5.1 | 249/249 | 18/56 |

The 18 controls without a run of spaces before a delimiter agree
everywhere. In all 38 remaining cases the two browsers already differ
from the pinned rule on the **first** read. The sets of wrong answers
overlap. Heather checks 64 distinct inequalities across the two
browsers, each against the corresponding model result. The theorem
covers the recorded values. Running an engine and collecting its reply
remain outside the proof.
