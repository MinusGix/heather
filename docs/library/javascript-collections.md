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
A [second reader](../../scripts/ecma-import/visit_model.py) handles
[Map and Set `forEach`](javascript-iteration.md). It accounts for
unbounded growth during callbacks.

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
rebuilds all 19 headers and step sequences from the extracted trees.
ESMeta 0.7.3 represents an internal slot name as a String and the two
non-negative results of the Set helpers as general mathematical values.
The audit reports these normalizations. The importer keeps the narrower
source types. ESMeta leaves the two Set replacement instructions as prose.
The comparison requires the exact sentences and the source reader checks
which entry is replaced.

[Edition review](../../scripts/ecma-import/review.py) compares all 19
with the pinned draft. Only the exact 2025 snapshot gets an exemption for
the two absent Map insertion methods. Both are reported as additions.

The state records rows by object identity. Slot membership and callability
are supplied for the fixed identities under test. User code can change any
collection and the extra state. A throw retains those effects. `size`
uses the library's nearest-even dyadic conversion to binary64. A general
proof of correct rounding remains separate. The model exposes the internal
lists for reasoning. Construction, iterators and weak references need
their own rules. See the [design and feature list](javascript-design.md).

## What the callback can do

[Keyed::miss](../../examples/javascript/collection_laws.hthr) is a way
to reason about a missing key without opening two loops. Take any receiver
with the Map slot, any callable `f`, a key `x` missing from its data and
an initial state `s`. The two sides below have equal results and equal
final states.

```text
m.getOrInsertComputed(x, f)
    =
let v ← Call(f, undefined, « CanonicalizeKeyedCollectionKey(x) »)
perform Map.prototype.set on m with (x, v)
return v
```

Here `set` means the generated intrinsic. Looking up a public property
named `set` could run a getter. The proof makes no assumption that `f`
leaves the collection alone.

| Hypothesis | Consequence |
|---|---|
| The receiver lacks the slot | `bad_receiver` gives the model's TypeError action, including allocation. |
| The argument is non-callable | `bad_callback` gives the same action even on a hit. |
| A live entry exists and the argument is callable | `cached` returns its payload with the initial heap. |
| The callback throws | `callback_throw` preserves the thrown value and the entire state at the throw. |
| The callback returns normally | `callback_done` writes into its final heap. If the callback inserted the key, `reentrant` keeps that position, the prefix, and the suffix. |
| Calling the argument here would just return `v` without changing state | `constant` permits replacement by `getOrInsert(x, v)` for values already evaluated. |
| The operation returned normally | `again` shows that a second call with an equivalent key and **any** callable returns the first result with no further effects. |

The last row includes a first result of `undefined`. Replacing the
presence test by `m.get(x) !== undefined` would invalidate the theorem.

## What a client can forget

The proof uses three views of a collection.

1. [The ordered split](../../examples/javascript/collection_search.hthr)
   preserves holes. `Rows::first_iff` says exactly what the search
   returns. A hit reconstructs the original list with an unmatched prefix,
   one live match and the untouched suffix. A miss excludes any match.
   `seek_put` fixes the position after writing. `counts` and `length`
   distinguish the live count from the number of rows.
2. [The list of matches](../../examples/javascript/collection_rep.hthr)
   counts even duplicates. An edit at an equivalent key replaces or drops
   the first match. All other keys retain their whole list. This also
   explains why a claim about deletion needs a hypothesis. Starting with
   two live copies of a key, deleting one can reveal the other.
3. [The functional view](../../examples/javascript/collection_keys.hthr)
   associates each argument with `None` or `Some(payload)`.
   `Rows::Good` requires normalized stored keys and exactly that list of
   matches at every argument. It holds initially and after clearing.
   `Keyed::map_update` and `set_update` preserve it through insertion and
   deletion. `Rows::as_zero` then permits a direct `SameValueZero` search
   over stored keys. The proofs about callbacks above do not need this
   invariant.

`Keyed::set_has_iff` connects `Set.prototype.has` with `SetDataHas`, which
goes through a numeric index and uses the specification's identity test.
`add_index` shows that adding a present value preserves its index and
adding a missing one uses the old list length. `clear_size` gives `+0`.
`index_after_clear` still gives the old length for the next insertion.

## Can two keys ever be told apart?

[Keyed::tests_iff](../../examples/javascript/collection_context.hthr)
connects the collection algorithm to the
[equality context proof](../../examples/javascript/comparison_context.hthr).
Two values agree in all `Map.has` tests on a valid receiver exactly when
they agree against every right operand of `===` and `==`. Loose comparison
includes the result or throw and the state left by conversion. The Map
and the comparisons can run in different machines.

One Map suffices to separate unequal keys. Start with an empty Map and
use the generated `set` to store `undefined` under the first key.
`has` distinguishes the two arguments. `get` on this example would
return `undefined` for both.

## How to compare real calls

From the repository root use a script shell, for instance

```sh
scripts/ecma-import/compare-collections.py --engine node --replay
scripts/ecma-import/compare-collections.py --upsert --engine node --replay
scripts/ecma-import/compare-collections.py --for-each --engine node --replay
```

Use a shell with both 2026 methods for the second command. Repeat
`--engine` for other shells. The [browser setup](javascript-web.md)
supports `--chromium PATH` and `--firefox PATH`. To also run the scripts
in [Test262 at 3bdf15a](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7)
add `--test262 PATH` to a command with a shell. The importer checks
the files and harness content before executing them.

The [JavaScript fixture](../../scripts/ecma-import/collection-cases.js)
uses the intrinsics with explicit receivers. It records a result or
exception, each callback's actual receiver and arguments, and both
collections in iteration order. It tests two objects of the same shape,
two symbols with the same description, both signs of zero, `NaN` and
Proxies around real collections. A revoked callable Proxy still passes
the callability test. Only a miss reaches
`ValidateNonRevokedProxy` and throws. The callback can change either
collection and then return or throw.

The [Heather fixture](../../examples/javascript/collection_observations.hthr)
executes the same edits with the translated methods. The correspondence
here uses an ordered projection of the live entries. It does not assume
a particular iterator implementation. The equations are written under
`target/ecma` in `collections.hthr` and `upserts.hthr`. For long scripts the
[driver](../../scripts/ecma-import/collection_probes.py) proposes concrete
intermediate heaps to avoid repeatedly reducing the same list of edits.
[The certificate](../../examples/javascript/collection_steps.hthr)
requires equality with each generated step. If a suggested row is wrong
even a following `clear` cannot hide the error.

The two size getters count live entries. The fixture uses a
[proved conversion](../../examples/javascript/collection_size.hthr)
to check zero, one and two against independent binary64 literals.
`CollectionProbe::measured` justifies this shortcut for both getters.
`Collections::exact_cell` works for any format at an even half-step
with a valid significand and exponent.

### Results for the pinned rules

| Inputs | Engines | Heather observations per engine | Test262 per shell |
|---|---|---:|---:|
| Map and Set `forEach` | QuickJS, SpiderMonkey 128, Node 24 and 26, Chromium 156, Firefox 153 | 224 / 224 | 100 / 100 in 52 files |
| Common Map and Set | QuickJS, SpiderMonkey 128, Node 24 and 26, Chromium 156, Firefox 153 | 452 / 452 | 334 / 334 in 167 files |
| `getOrInsert` and `getOrInsertComputed` | Node 26, Chromium 156, Firefox 153 | 409 / 409 | 65 / 65 in 33 files |

Each row uses the same cases for all listed engines. The older three
shells lack both insertion methods. Test262 ran only in the listed script
shells. Its counts include strict and non-strict runs as requested by
each file. The Heather counts include one equation per input even when
all engines proposed the same answer.
