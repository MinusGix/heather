# What does `document.all` denote?

On a fresh HTML page these expressions have an unusual combination of results.

```js
const a = document.all
typeof a         // "undefined"
Boolean(a)       // false
a === undefined  // false
a ?? "fallback"  // a
a || "fallback"  // "fallback"
```

The [HTML contract](https://github.com/whatwg/html/blob/dfb63a41172a0a91253f9165cf6db69cd6a396ca/source#L9742-L9746)
gives `HTMLAllCollection` both the `[[IsHTMLDDA]]` slot and a `[[Call]]`
method. ECMA-262 uses the slot before callability in `typeof`. Neither
check uses JavaScript's usual conversion of an object to a primitive.

[Browser](../../examples/javascript/platform.hthr) takes a collection
identity for each document. Two fields require a proof that each such
identity has the slot and the method. A client cannot supply an ordinary
object with neither. [The laws](../../examples/javascript/web_laws.hthr)
derive the three results above and callability from those requirements.
`Browser::logical` works with any evaluation that fetched this value.
`&&=` and `??=` preserve the state after the fetch. Only `||=` evaluates
the right side and attempts a write if that evaluation succeeds.

## Getter, property and write

[HTML](https://github.com/whatwg/html/blob/dfb63a41172a0a91253f9165cf6db69cd6a396ca/source#L160347-L160364)
declares `[SameObject] readonly attribute HTMLAllCollection all`.
[Web IDL](https://github.com/whatwg/webidl/blob/fac975b6f6c86c94723696d68ab12e367d42091b/index.bs#L12317-L12444)
puts this accessor on the prototype, without a setter.
`DocumentAll::stable` uses `[SameObject]` as an explicit premise about the
getter. Two unshadowed reads that invoke the getter for the same document
compare strictly equal. The heap, including the contents of a live
collection, may change between reads.

```js
const original = document.all
const getter = Object.getOwnPropertyDescriptor(Document.prototype, "all").get
const image = document.createElement("img")
image.name = "all"
document.body.append(image)
document.all === image            // true
getter.call(document) === original // true
image.remove()
document.all === original         // true
```

`Document` has a [named getter with LegacyOverrideBuiltIns](https://github.com/whatwg/html/blob/dfb63a41172a0a91253f9165cf6db69cd6a396ca/source#L11927-L11945).
An [eligible image with that name](https://github.com/whatwg/html/blob/dfb63a41172a0a91253f9165cf6db69cd6a396ca/source#L13001-L13055)
can hide the inherited accessor. `DocumentAll::shadow` proves this when
the ordinary own descriptor is absent and the named lookup supplies the
image. The theorem takes a resolved named result. It does not construct a
DOM, maintain the list of supported names, or simulate a live collection.

Writes follow a different path. With no named setter, Web IDL requests
an own descriptor **ignoring named properties** and calls the generated
`OrdinarySetWithOwnDescriptor`. `write_ordinary` identifies that path with
`OrdinarySet` at the fixed key and receiver. In the ordinary heap with
the readonly descriptor still in place, `readonly` proves refusal for
every attempted value, with or without an image. The proof stops before
`[[DefineOwnProperty]]`. It says nothing about changing the prototype
or redefining the attribute.

`or_readonly` composes a successful read, a successful right side and a
refused write through JavaScript's actual logical assignment algorithm.
Sloppy `document.all ||= v` can evaluate to `v` without storing it.
Strict code allocates a TypeError **after** the right side. The premise
about refusal is in that later state because the right side could have
redefined the property.

## A local correction to review

The pinned [Web IDL fallback](https://github.com/whatwg/webidl/blob/fac975b6f6c86c94723696d68ab12e367d42091b/index.bs#L14061-L14081)
ends in `Perform ? OrdinarySetWithOwnDescriptor(…)`. This propagates an
abrupt completion and discards a normal result. ECMA-262 requires a
[Boolean on normal return](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L3313-L3317).
[OrdinarySet](https://tc39.es/ecma262/#sec-ordinaryset) forwards the result.

The importer checks the missing return before writing anything.
`FORWARD` is a **local hypothesis** changing the last `Perform ?` to
`Return ?`. A revision, section, operation, old action, new action and
reason accompany it. An upstream change to `Return` makes the overlay
stale. This is separate from the edition-specific TC39 correction in
the [ECMA-262 review](javascript-design.md#reviewing-another-edition).
The read and classification results need no correction. The conclusions
about Web IDL writes are conditional on this interpretation.

The same pinned inputs also determine [which objects can accept private
elements](javascript-private.md#which-receivers-can-the-browser-reject).
Those operations do not call the Web IDL setter.

## Reproduce the import

```sh
scripts/ecma-import/web.py
scripts/ecma-import/web.py --as-written
```

The second command should fail with `without a Boolean result`. The
first regenerates in memory and checks exact bytes. Use `--write` to
update both generated files. [web.json](../../examples/javascript/web.json)
contains only the selected facts and their sources. To repeat the source
extraction, supply **all three** full upstream files at the listed commits.

```sh
scripts/ecma-import/web.py --html path/to/html/source \
  --webidl path/to/webidl/index.bs --ecma path/to/ecma262/spec.html
```

[The readers](../../scripts/ecma-import/web_source.py) check entire file
hashes and identify particular declarations and numbered steps. They
extract attributes, descriptor flags, visibility decisions and the two
different arguments to `LegacyPlatformObjectGetOwnProperty`. The
[generator](../../scripts/ecma-import/web.py) specializes the control
flow for a non-index string on a document. It assumes the selected
interface has no additional setter in another specification. It does
not parse arbitrary Bikeshed, HTML prose or Web IDL. K1 checks theorems
about the resulting definitions. Reviewing the selections and the
specialization is still necessary.

## Comparing real browsers

The [browser cases](../../scripts/ecma-import/web-cases.mjs) run in
temporary headless browser profiles. Each experiment gets a fresh
same-origin blank frame. No site or account is needed. Supply one or
both executables. This optional check uses Node 24, Python 3.11 or
later and the release build of Heather.

```sh
npm install --prefix target/ecma/browser --ignore-scripts --save-exact puppeteer-core@26.3.0
scripts/ecma-import/compare-web.py --chromium /path/to/chromium \
  --firefox /path/to/firefox --test262 target/ecma/test262 --replay
```

Omit `--test262` to skip the 16 pinned Annex B runs. Eight cover
[assignments and typeof](javascript-assignments.md). Eight exercise the
[four equality operators](javascript-loose.md#checking-real-comparison-traces).
Those execute with `$262.IsHTMLDDA` supplied by the frame's own document.
The callability probe makes `Reflect.apply` read a throwing `length` getter
on the argument list. The target passes the callability check before that
getter runs. This avoids invoking the collection. Values are classified
by strict identity inside the frame, before JSON serialization can lose
the distinction between the collection and `undefined`.

[The Heather experiment](../../examples/javascript/web_observations.hthr)
uses a store projected to one property name, `"all"`. Every reference
in the experiment has that key and uses the base as receiver. There are
19 individual queries plus 80 assignments, from four operators, strict or
sloppy code, a normal or throwing right operand, and five setups.

- The attribute is unshadowed.
- An image named `all` is present.
- The right side adds that image.
- The right side removes that image.
- The target is a plain writable property initialized with the collection.

Each assignment records completion, the count of right side evaluations,
the next read of the target and the document read after removing the
image. The right side returns `true` or throws `null` **after** its effects.

| Tested version | Matches the model | Test262 Annex B |
| --- | ---: | ---: |
| Firefox 153.5.1 ESR | 99/99 | 16/16 |
| Chromium 156.0.8078.79 | 93/99 | 16/16 |

All six differences had an image present at write time or descriptor
inspection. Chromium reported `writable: true` on the named property
and returned `true` from `Reflect.set`. Firefox and the model returned
`false` for each. Four strict writes completed normally in Chromium in
place of the model's TypeError. They were `=` and `&&=` with an image
already present, plus `=` and `||=` when the right side inserted it.
Both browsers still read the image and returned the collection after
removal. [Web IDL issue 1536](https://github.com/whatwg/webidl/issues/1536)
discusses a related distinction when a legacy platform object is a
**prototype**. Here the document itself is the receiver.

The command exits nonzero on disagreement. [The comparison](../../scripts/ecma-import/probe_results.py)
sends every distinct answer to Heather and counts only failed `Refl()`
proofs as mismatches. See `target/ecma/web-candidates.hthr` for all
proposals, `web-disagreements.hthr` for the six rejected ones, and
`web.hthr` for the 99 accepted ones. Both Rust kernels replayed the
accepted equations at the normal limits. A match is evidence about a
particular input and implementation. It cannot establish that the
Web IDL correction is the intended one.
