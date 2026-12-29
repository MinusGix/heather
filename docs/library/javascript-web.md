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

## Reproduce the import

```sh
scripts/ecma-import/web.py
scripts/ecma-import/web.py --as-written
```

The second command should fail with `without a Boolean result`. The
first regenerates in memory and checks exact bytes. Use `--write` to
update the generated file. [web.json](../../examples/javascript/web.json)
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
