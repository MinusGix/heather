# Map and Set in Heather

What if the callback asked to supply a missing value inserts the key itself?

```js
const m = new Map();
const result = m.getOrInsertComputed(-0, key => {
  m.set(key, "during");
  m.set(1, "later");
  return "final";
});
```

[The 2026 algorithm](https://tc39.es/ecma262/2026/#sec-map.prototype.getorinsertcomputed)
passes `+0` to the callback. The answer is `"final"` and iteration
visits `[+0, "final"]` before `[1, "later"]`. The second search finds the
entry the callback made. Updating it leaves its position intact. Reusing
the first search would lose the second key or create a duplicate.

## Follow the two searches

From the repository root, with the release checker built, run

```sh
scripts/ecma-import/translate.py --show Map.prototype.getOrInsertComputed
scripts/ecma-import/translate.py --uses SameValue
target/release/heather check examples/javascript/keyed.hthr
```

The [source reader](../../scripts/ecma-import/collections_model.py)
takes 17 rules from the [pinned release](../../examples/javascript/spec.html).

- `RequireInternalSlot` checks for an Object and for the named slot.
  The internal helper carries the checked identity into the next step.
  The abstract operation itself returns the unit value on success.
- Map and Set have methods for testing, deleting, clearing and measuring.
  Map also has `get`, `set`, `getOrInsert` and `getOrInsertComputed`.
  Set has `add`. Each method takes its receiver explicitly.
- `SetDataIndex`, `SetDataHas` and `SetDataSize` expose the index, presence
  and count on the internal list. A deletion leaves a hole. Indices count
  holes and size skips them.

The [generated definitions](../../examples/javascript/keyed.hthr) use a
shared [list of rows](../../examples/javascript/collection_data.hthr).
A live entry has a key and a payload. Map payloads are arbitrary ECMAScript
values, including `undefined`. Set uses unit. Deletion changes one row to
`Vacant`. A Map with a live `undefined` value returns it without calling
the callback. A missing key triggers the call. An invalid callback throws
even if the key is present.

The source reader extracts a match, an optional edit and an answer from
each search loop. It checks the binding of the entry, the live-key guard,
the operands to `SameValue`, the two field writes on deletion and the
argument list to `Call`. It reads each loop at its own position. The
[call checker](../../scripts/ecma-import/check_calls.py) separately requires
a successful slot check for the list access. Inside the second half of
the conjunction, the first test rules out an empty key. Evidence for
one entry does not carry into the next loop.

## What the audit covers

The [ESMeta comparison](../../scripts/ecma-import/compare-esmeta.py)
rebuilds all 17 headers and step sequences from the extracted trees.
ESMeta 0.7.3 represents an internal slot name as a String and the two
non-negative results of the Set helpers as general mathematical values.
The audit reports these normalizations. The importer keeps the narrower
source types. ESMeta leaves the two Set replacement instructions as prose.
The comparison requires the exact sentences and the source reader checks
which entry is replaced.

[Edition review](../../scripts/ecma-import/review.py) compares all 17
with the pinned draft. Only the exact 2025 snapshot gets an exemption for
the two absent Map insertion methods. Both are reported as additions.

The state records rows by object identity. Slot membership and callability
are supplied for the fixed identities under test. User code can change any
collection and the extra state. A throw retains those effects. `size`
uses the library's nearest-even dyadic conversion to binary64. A general
proof of correct rounding remains separate. The model exposes the internal
lists for reasoning. Construction, iterators and weak references need
their own rules. See the [design and feature list](javascript-design.md).
