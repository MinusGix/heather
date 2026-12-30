# What can a URLSearchParams client tell apart?

Consider two sequences of entries, distinguishing their order.

```js
const x = new URLSearchParams([["b", "1"], ["a", "2"], ["b", "3"]]);
const y = new URLSearchParams([["a", "2"], ["b", "1"], ["b", "3"]]);
x.getAll("b");                     // ["1", "3"]
y.getAll("b");                     // ["1", "3"]
[...x.keys()];                     // ["b", "a", "b"]
[...y.keys()];                     // ["a", "b", "b"]
```

Even after arbitrary edits, a client restricted to the list methods
below can never distinguish these two starting lists by the answers it
gets. Enumerating the names already tells them apart. Swapping the two
values of `b` would also be observable, using just one `getAll` call.

[`SearchParams::all_tests`](../../examples/javascript/url_context.hthr)
proves that the following tests for equality are equivalent.

1. Every finite program of `append`, `delete`, `get`, `getAll`, `has`,
   `set` and `sort` gives the same replies and the same size at every
   prefix, including after the last operation.
2. Sorting the two lists yields identical sequences of entries.
3. For each possible name the two `getAll` answers are equal.

Here the programs contain already converted arguments. This makes the
scope important. A string conversion hook that enumerates the list can
still tell the difference. The state is an existing **detached**
`URLSearchParams`, whose associated URL is null. The URL standard's
update algorithm returns immediately in this case. The model starts
after the platform receiver checks and ends at the IDL reply. It does
not model creation of the JavaScript array for a sequence or general
URL parsing. The [serialization proof](javascript-url-encoding.md)
extends the list model to form encoding and synchronization with an
attached opaque URL.

## Three standards to one typed call

Run these commands from the repo root with a built Heather CLI.

```sh
scripts/ecma-import/web_strings.py
scripts/ecma-import/url_methods.py
target/release/heather check examples/javascript/url_arguments.hthr
```

The [projection](../../examples/javascript/url-methods.json) records file
digests, source URLs, line ranges, argument shapes and instructions.
To reproduce it, get the files at exactly those commits, then run

```sh
scripts/ecma-import/url_methods.py --url path/to/url.bs \
  --infra path/to/infra.bs --webidl path/to/index.bs
```

The [reader](../../scripts/ecma-import/url_reader.py) uses the URL
interface declarations to find the methods, checks argument order in
the algorithm headings, and decodes each complete step. The
[translator](../../scripts/ecma-import/url_methods.py) matches the
instruction sequences against the method signatures. An edit that
changes just one side, removes an update or introduces an unsupported
case stops generation. With no source paths the same command checks
the pinned projection and both generated files offline. Use `--write`
to regenerate the files. As with the [ECMAScript importer](javascript-design.md),
the readers and the translation from prose are reviewed code.

| Source | Generated or checked behavior |
| --- | --- |
| [URL](https://url.spec.whatwg.org/#interface-urlsearchparams) | [Eight list operations](../../examples/javascript/url_methods.hthr), including the `size` getter. The mathematical length is always available. Returning it as an unsigned long requires a proof that it fits in 32 bits. |
| [Infra](https://infra.spec.whatwg.org/#list-sort-in-ascending-order) | A permutation in ascending order that preserves the order of ties. The inputs to the comparator are UTF-16 units. |
| [Web IDL](https://webidl.spec.whatwg.org/#es-overloads) | [Argument conversion and dispatch](../../examples/javascript/url_calls.hthr) for these non-variadic, non-overloaded methods. The required and optional inputs all have type `USVString`. |

The Web IDL reader follows the effective overload set through arity
selection. Each possible argument count here selects at most one
signature. The distinguishing argument index stays at −1. The reader
checks the guards of the branches that cannot run and the complete
sequence of applicable conversions. Argument counts are checked before
any conversion, extra arguments are ignored, and supplied arguments
are converted from left to right.

## Conversion can change the receiver

```js
const p = new URLSearchParams();
p.append("a", { toString() { p.append("a", "inside"); return "outside"; } });
p.getAll("a");                     // ["inside", "outside"]
p.set("a", undefined);
p.getAll("a");                     // ["undefined"]
p.delete("a", undefined);
p.has("a");                        // false
```

[`SearchParams::after`](../../examples/javascript/url_arguments.hthr)
shows that `append` uses the list left by the *second* conversion, even
if both hooks changed the list. `abrupt` shows that a failing second
conversion keeps its effects and skips the `set`. `short` shows that
`set` with just one argument reaches the arity error before converting
the name. `omitted` and `required` distinguish the two uses of
`undefined` in this example.

The same file closes the loop on [the 2,049 strings](javascript-strings.md).
Start with an arbitrary list. Append a JavaScript string name and value,
then ask for all values under a second JavaScript string name.
`collision` proves that the new value extends the earlier answer
**if and only if** both names have identical UTF-16 after repair.
`replacement_keys` specializes the observation to the name U+FFFD.
The first name can be exactly the 2,049 distinct strings in the earlier
enumeration, even when a previous entry has the same value.

## Why the sorting proof works

A supplementary scalar becomes two UTF-16 units. For example, U+10000
starts with 0xD800, so it sorts *before* U+E000. The
[comparison theorem](../../examples/javascript/url_order.hthr) relates
the lexicographic order of the encoded units to the generated
ECMAScript String comparison, for all representable scalar strings.

The standard library gives a sorted permutation. The remaining
[stability proof](../../examples/javascript/stable_sort.hthr) works
for arbitrary keys with a comparison. During insertion, every item
that changes sides with the new item has a strictly smaller key.
Filtering to any one key therefore preserves order, including repeated
copies. Conversely, two sorted lists with identical groups must start
with the same item. Each first key is at most the other, and the
corresponding groups have equal heads. Cancel the heads and repeat.

[`satisfies` and `determines`](../../examples/javascript/url_sort_laws.hthr)
show that these requirements specify exactly one result. `complete`
uses `getAll` alone to recover each group, because the name is already
known. Finally, [the operation laws](../../examples/javascript/url_laws.hthr)
prove that all reads depend only on these groups and every edit
preserves agreement on them. Induction over the generated `execute`
steps gives the result for arbitrary finite programs.

[Mutation tests](../../scripts/ecma-import/test.py) check three mistakes
that still type check. The tests reverse the input before sorting,
keep the other copies after `set`, or convert a supplied optional
`undefined` into a string. In each case a proof fails. The test
restores the original generated files and checks the proof again.

## Sources and verification

The final [argument proof](../../examples/javascript/url_arguments.hthr)
and its dependencies replayed in both Rust kernels and Lean with 5,938
globals. The [source snapshot](../../examples/javascript/url-methods.json)
identifies the exact URL, Infra and Web IDL revisions. Source fragments
and translations are adapted from WHATWG standards, copyright © WHATWG
(Apple, Google, Mozilla, Microsoft). See the
[upstream license](../../examples/javascript/LICENSE-WHATWG) for the
terms applying to source code and prose. Web IDL also
[credits the W3C WebIDL Level 1 Recommendation](https://github.com/whatwg/webidl/blob/fac975b6f6c86c94723696d68ab12e367d42091b/index.bs#L15630-L15633).

## Comparing browsers to Web Platform Tests

The [Window runner](../../scripts/ecma-import/wpt.mjs) uses the original
[testharness.js and nine URLSearchParams files](https://github.com/web-platform-tests/wpt/tree/268d47fe0e5c674060fc32e088cf956d754715b0/url)
from Web Platform Tests. It checks the SHA-256 of every file and the
number of tests registered in each document. Each file gets a fresh
offline document. This covers the Window variant of the `.any.js`
tests. No upstream tests run in the default build.

Given a WPT checkout at `268d47fe0e5c674060fc32e088cf956d754715b0`,
run these commands from the Heather root. Only the nine pinned files
under `url/` and `resources/testharness.js` are required. Verification
works before installing the browser driver.

```sh
node scripts/ecma-import/wpt.mjs /path/to/wpt --verify
npm install --prefix target/ecma/browser --ignore-scripts --save-exact puppeteer-core@26.3.0
node scripts/ecma-import/wpt.mjs /path/to/wpt chrome /path/to/chromium
node scripts/ecma-import/wpt.mjs /path/to/wpt firefox /path/to/firefox
```

Chromium 156.0.8078.79 and Firefox 153.5.1 each passed 49 of 51
tests. Both missed the same two cases in
[delete](https://github.com/web-platform-tests/wpt/blob/268d47fe0e5c674060fc32e088cf956d754715b0/url/urlsearchparams-delete.any.js).
The runner prints the failing names and exits unsuccessfully for these
versions. The cases involve an associated URL and are outside the
detached list theorem above. The following separates the initial
parse from the effect of deleting the only query parameter.

```js
for (const fragment of ["", "#test"]) {
  const url = new URL("data:space    ?test" + fragment);
  const before = url.pathname;
  url.searchParams.delete("test");
  console.log(JSON.stringify([before, url.pathname]));
}
```

In this table each `␠` stands for one literal space.

| Implementation | Before deletion | After deletion | After deletion with fragment |
| --- | --- | --- | --- |
| [URL Standard](https://github.com/whatwg/url/blob/a08ef586d5425254f5555838ab91ef80445b5843/url.bs#L3034-L3070), Node 24.22.3 and 26.15.1 | `"space␠␠␠%20"` | `"space␠␠␠%20"` | `"space␠␠␠%20"` |
| Chromium 156 | `"space␠␠␠␠"` | `"space␠␠␠␠"` | `"space␠␠␠␠"` |
| Firefox 153 | `"space␠␠␠␠"` | `"space"` | `"space␠␠␠␠"` |

Both browsers keep all four spaces on input. Firefox also drops them
when the query disappears and there is no fragment. The standard
encodes the last space before `?` or `#` and leaves the path alone
when the associated query changes. The [opaque path model](javascript-url-encoding.md)
checks both reads, including the state before deletion.
