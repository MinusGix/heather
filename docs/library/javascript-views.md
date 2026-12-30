# When does a DataView become usable again?

```js
const b = new ArrayBuffer(2, { maxByteLength: 3 })
const v = new DataView(b, 1, 0)

function inspect(v) {
  function read(key) {
    try { return v[key] }
    catch (e) { return e.name }
  }
  return [v.buffer === b, read("byteLength"), read("byteOffset")]
}

inspect(v)
b.resize(0)
inspect(v)
b.resize(1)
inspect(v)
b.transfer()
inspect(v)
```

Each row uses the **same view**. An empty view fits at the end of its
buffer. It falls out of bounds when its start lies beyond the end.

| Action | Buffer identity preserved? | 2026 length and offset | Draft length and offset |
|---|---|---|---|
| Create the view | Yes | 0, 1 | 0, 1 |
| Shrink to zero | Yes | Both throw TypeError | +0, +0 |
| Grow back to one | Yes | 0, 1 | 0, 1 |
| Detach by transfer | Yes | Both throw TypeError | +0, +0 |

The two numeric getters change under
[merged tc39/ecma262#3972](https://github.com/tc39/ecma262/pull/3972).
Calling a getter on a proxy for the view still throws. Even on a
genuine view, a zero result in the draft does not justify a byte read.

## The cutoff

The [view slots](../../examples/javascript/view_data.hthr) hold the
buffer's object identity, the offset and either a fixed byte count or
`~auto~`. The [witness](../../examples/javascript/view_witness.hthr)
keeps the buffer and the length observed for this operation. A
detached witness has no cached number. A tracking view uses the
buffer size observed by this witness, including when another agent
can grow a shared buffer.

For an attached witness with cached length `n`, the smallest size at
which the view fits is

- `offset + length` for a fixed-length view
- `offset` for a length-tracking view.

[`ViewWitness::boundary`](../../examples/javascript/view_bounds.hthr)
proves both directions. The same file proves that every consistent
view which fits has a byte length and that its last boundary is at
most `n`. Equality at the end gives exactly zero for a tracking view.
`bounds_unchanged` proves that the 2025 and 2026 tests agree on every
witness, including the failure of an internal assertion. The broad
2025 note about zero-length views does not override the actual offset
test. The 2026 note states the end condition explicitly.

## What can a caller observe?

Start with the [three getter definitions](../../examples/javascript/view_getters.hthr)
and the [edition changes](../../examples/javascript/view_versions.hthr).
The [runtime](../../examples/javascript/view_state.hthr) reads the
buffer from the current state. A successful receiver check is necessary
before the view slots can be used. A type error is an abrupt JavaScript
completion with an allocation. An absent internal result records an
inconsistent input to the model.

[`Views::length_change` and `Views::offset_change`](../../examples/javascript/view_changes.hthr)
give the same necessary and sufficient condition for a difference in
the pair of completion and final state. The receiver must pass the
brand check and the resulting witness must be out of bounds. A missing
witness or inconsistent assertion is never counted as a JavaScript
exception or evidence of a change.

The [effect equations](../../examples/javascript/view_effects.hthr)
make the distinction explicit. A growable shared buffer requires a
sequentially consistent read of its eight-byte length block. Both
editions retain that event. The release allocates the exception
after the read. The draft returns positive zero with no allocation.
The [buffer identity proof](../../examples/javascript/view_dispatch.hthr)
does not need a length read at all. The theorems quantify over the
chosen bytes. Consistency of a candidate execution has its own
[memory rules](javascript-memory.md).

## Reproduce the getter comparison

```sh
scripts/ecma-import/view_editions.py
scripts/ecma-import/translate.py --show IsViewOutOfBounds
target/release/heather check examples/javascript/view_effects.hthr
scripts/ecma-import/compare-views.py --engine node --replay
```

The [edition reader](../../scripts/ecma-import/view_editions.py)
checks the excerpts for [2025](../../examples/javascript/view-2025.html),
[2026](../../examples/javascript/view-2026.html) and the
[draft](../../examples/javascript/view-draft.html), including the
draft's annex entry. To check full copies of `spec.html`, add
`--earlier FILE --source FILE --draft FILE` to the first command.
The [step reader](../../scripts/ecma-import/view_model.py) follows
the witness binding and preserves the two comparison operators,
the connective, the read order and the action on failure.
[ESMeta](../../scripts/ecma-import/view_tree.py) reconstructs all
47 steps for these six operations. Its type for `GetViewByteLength` and its assertion about
the cached length admit a general mathematical value. The source
requires non-negative integers.

The [engine fixture](../../scripts/ecma-import/views-cases.js) creates
real buffers and views and performs the requested resizes, growth or
transfer. The [formal comparison](../../examples/javascript/view_observations.hthr)
starts at the resulting slots. Construction and changes to the buffer
are assumptions in this comparison. A theorem checks each getter
equation over arbitrary remaining VM operations. The allocation
records identify the exception kind. The equations also count
length reads. Only the values, thrown error kinds and buffer identity
are observed on the engines.

All 205 fixtures reduce to 179 distinct model inputs. The
[comparison script](../../scripts/ecma-import/compare-views.py)
requires proof of both predictions for each input. It rejects a
mixture of the two behaviors and reports unsupported features.

| Engine | Matches both | Matches only 2026 | Matches only draft | Unsupported |
|---|---:|---:|---:|---:|
| Node 24.22.3 and 26.15.1, each | 151 | 54 | 0 | 0 |
| SpiderMonkey 128.14 | 151 | 54 | 0 | 0 |
| Chromium 156 | 151 | 54 | 0 | 0 |
| Firefox 153.5.1 | 151 | 54 | 0 | 0 |
| QuickJS 2025-04-26 | 31 | 0 | 0 | 174 |

QuickJS lacks the resize, grow and detach operations used here.
Its 31 supported cases cannot distinguish the two editions.

The optional Test262 run uses [37 files at 3bdf15a6](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype),
in strict and non-strict mode. These expect the **draft** results.
With this checkout at `target/ecma/test262` run

```sh
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --group views --engine node
```

SpiderMonkey and both Node versions each passed 62 of 74 runs.
The 12 failures are the detached, resizable fixed and resizable
tracking cases for both numeric getters in both modes. QuickJS
passed all 60 supported runs and lacked the facilities for 14.
Both failed and unsupported runs give a nonzero exit status.

## How many whole elements fit?

A length-tracking `Uint32Array` at byte 4 reports two elements. What
does that tell us about its buffer? The buffer had at least **12 bytes**
and at most **15 bytes** when the getter read its length. Three trailing
bytes cannot form another element.

```js
const buffer = new ArrayBuffer(12, { maxByteLength: 20 })
const tracking = new Uint32Array(buffer, 4)
const fixed = new Uint32Array(buffer, 4, 2)

for (const n of [3, 4, 7, 8, 11, 12, 15, 16]) {
  buffer.resize(n)
  console.log(n, tracking.length, tracking.byteLength,
              tracking.byteOffset, fixed.length)
}
```

| Buffer bytes | Tracking length | Tracking bytes | Tracking offset | Fixed length |
|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | 0 | 0 |
| 4 | 0 | 0 | 4 | 0 |
| 7 | 0 | 0 | 4 | 0 |
| 8 | 1 | 4 | 4 | 0 |
| 11 | 1 | 4 | 4 | 0 |
| 12 | 2 | 8 | 4 | 2 |
| 15 | 2 | 8 | 4 | 2 |
| 16 | 3 | 12 | 4 | 2 |

The zero rows differ. Below the offset, the view is out of bounds.
From byte 4 through byte 7 the view is usable and empty. An explicitly
sized view recovers its original length as soon as its entire span fits.

[`TypedWitness::range`](../../examples/javascript/typed_tracking.hthr)
proves the inverse calculation for all 12 element types. Let `n` be
the byte count read from an attached, variable-length buffer, `a` the
offset, and `s` the element width. For a tracking view, the natural
number returned before conversion to a JavaScript Number is exactly `k`
if and only if

- `n < a + (k + 1) * s` and
- either `k = 0` or `a + k * s <= n`.

This explains why the zero interval includes arbitrarily short buffers.
[`TypedWitness::same_bounds`](../../examples/javascript/typed_bounds.hthr)
also proves that both kinds of view agree about bounds when they cover
the same byte span. It derives the span from the number of elements.
The separate byte-length slot plays no role in that decision.

### Why the byte-length slot matters

In 2025 `TypedArrayByteLength` checks the bounds and returns zero for
an empty array. In 2026 the caller handles bounds and the helper may
return the byte-length slot immediately. Can a caller see the change?

[`TypedView::Coherent`](../../examples/javascript/typed_view.hthr)
says both length slots are automatic together, or the byte count is
the element count times the width. Under that condition,
[`TypedWitness::preserved`](../../examples/javascript/typed_size.hthr)
proves that moving the check preserves the result.
[`ViewObjects::editions`](../../examples/javascript/typed_dispatch.hthr)
lifts it to the public getter with the same receiver, result, heap and
event log. Only a receiver with a TypedArray slot needs the premise.

Without the premise, `TypedWitness::incoherent` gives an explicit
counterexample. A record claiming zero elements and one byte returns
zero under the older rule and one under the newer rule. The example separates
the two formulas on inconsistent internal slots.

### Check the observations

```sh
scripts/ecma-import/translate.py --show TypedArrayByteLength
scripts/ecma-import/view_editions.py
target/release/heather check examples/javascript/typed_tracking.hthr
scripts/ecma-import/compare-typedviews.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --engine node --group typed-views
```

The [reader](../../scripts/ecma-import/typed_views.py) follows the
element and byte counts separately. The [tree comparison](../../scripts/ecma-import/typed_tree.py)
checks the bounds, brands, getter read orders and positive zero results
independently against ESMeta. The [object table](../../examples/javascript/view_objects.hthr)
distinguishes buffers, TypedArrays, DataViews and objects without any of
these slots. Inheriting the prototype or wrapping a view in a proxy does
not grant the slot. A detached view retains its brand and buffer identity.

The [560 fixtures](../../scripts/ecma-import/typed_view_probes.py)
start with valid views. Engines perform the edits. The formal comparison
starts from the resulting slots and the chosen length for a growable
shared buffer. The engine supplies `ArrayBuffer.isView`, buffer identity,
element count, byte length and offset, plus the buffer getter applied
both to the buffer and to the test receiver. The [proofs](../../examples/javascript/typed_observations.hthr)
also check allocations and count the chosen reads for each separate
call. Each size getter on a growable shared buffer makes one sequentially
consistent read. Getting the buffer identity makes none. Two successive
calls can see different lengths if another agent grows the buffer.

All 560 answers were available from at least one engine. Both Rust
kernels replayed the combined equations with zero axioms.

| Engine | Matched | Missing feature |
|---|---:|---:|
| Node 24.22.3 and 26.15.1, each | 560 | 0 |
| Chromium 156 and Firefox 153.5.1, each | 560 | 0 |
| SpiderMonkey 128.14 | 512 | 48 |
| QuickJS 2025-04-26 | 76 | 484 |

The two older shells lack `Float16Array`. The QuickJS build also
lacks the resize, grow and detach operations used here. The runner
rejects omissions that conflict with a successful use of a feature
in another fixture.

The [pinned Test262 group](../../scripts/ecma-import/shell_tests.py)
uses 100 files at [3bdf15a6](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins),
including the four BigInt subdirectories. The two Node versions and
SpiderMonkey passed all 200 strict and non-strict runs each. QuickJS
passed 144 and lacked features for 56. These are engine tests. They
do not execute the Heather definitions.

## Writing through a second view

A setter can finish successfully even when its index callback has just
made the whole view unusable. Here the getter saves two bytes before
the first callback runs.

```js
const b = new ArrayBuffer(10, { maxByteLength: 12 })
new Uint8Array(b).set([0xa5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0, 0x5a])
const reader = new DataView(b, 1, 8)
const writer = new DataView(b, 0, 9)
const saved = reader.getUint16(0)
const index = { [Symbol.toPrimitive]() { b.resize(0); return 1 } }
const value = { [Symbol.toPrimitive]() { b.resize(10); return saved } }
const flag = { [Symbol.toPrimitive]() { throw new Error("unexpected call") } }

writer.setUint16(index, value, flag)
Array.from(new Uint8Array(b))    // [0, 52, 18, 0, 0, 0, 0, 0, 0, 0]
```

The saved Number is `0x1234`. Omitting the read flag selects big
endian. The write flag is an ordinary object, so `ToBoolean` returns
true and the write goes little endian. The flag's hook never runs.
Shrinking to zero discards all ten bytes. The write restores just
the saved pair in reverse order, leaving zeroes on both sides.

Start at the [22 public methods](../../examples/javascript/view_methods.hthr).
The [two helpers](../../examples/javascript/view_access.hthr) perform
the checks in this order.

1. Require the DataView internal slot, then apply `ToIndex`. For a
   write, next call `ToBigInt` or `ToNumber` according to the element
   type. The [order proofs](../../examples/javascript/view_order.hthr)
   propagate a thrown value together with the state reached at that call.
2. Convert the flag to Boolean and take an **unordered** witness
   from the resulting heap. This differs from the length getter's
   sequentially consistent read on growable shared storage.
3. Reject an invalid view with `TypeError`. Only a valid view can
   get `RangeError` for an element that crosses its end. The
   [guard proofs](../../examples/javascript/view_guards.hthr) include
   every event recorded before the exception. In the draft, an
   empty view at offset zero and a detached view can both report
   `(+0, +0)`. [Reading byte zero](../../examples/javascript/view_zero.hthr)
   still distinguishes them by these two errors.
4. Read or write the selected bytes at `view.offset + index`. The
   [store](../../examples/javascript/view_store.hthr) updates one
   buffer identity, so all aliases see the same ordinary bytes.
   Shared operations retain the candidate execution and pass
   `false` as the typed array flag.

[`ViewAccess::through_hooks`](../../examples/javascript/view_roundtrip.hthr)
holds for arbitrary callbacks that finish the two conversions with
the given results. Require an ordinary buffer and
[room](../../examples/javascript/view_room.hthr) for both views
**after** those calls. If the element type, absolute address and
converted flags agree, the write followed by a numeric-index read
returns the element's projection of the supplied number. The theorem
also specifies the heap after each operation and preserves the bytes
outside the write. That guarantee starts after conversion. A callback
can change any byte.

[`ArrayElement::byte_copy`](../../examples/javascript/view_copy.hthr)
proves the converse at the byte level. Read any correctly sized byte
sequence, then store that value in the same element type. If the read
did not yield NaN, the resulting sequence is exactly the input for
matching flags and its reverse for different flags. The same file
lifts the result through user conversions in `ViewAccess::write_bytes`.
The NaN exclusion matters because a Number need not retain its
original NaN payload. Concurrent writes to shared buffers also fall
outside these ordinary-buffer proofs.

### A change inside the helper

The [built-in argument convention](../../scripts/ecma-import/view_editions.py)
supplies `undefined` for missing arguments. Fourteen Number methods
explicitly default the optional flag to false. The four BigInt methods
pass it through. [`ViewAccess::absent`](../../examples/javascript/view_flags.hthr)
proves that omission and explicit false have the same completion
and final state in those four cases. The four single-byte methods
hard-code true.

In 2026 `SetViewValue` returns `undefined` on success. The draft
returns `~unused~`. Each public method discards that normal
result and returns `undefined` itself. The importer checks all eleven
call sites. The [caller proofs](../../examples/javascript/view_setters.hthr)
compare the complete public computations, including abrupt exits and
failed internal assertions.

### Check the methods

```sh
target/release/heather check examples/javascript/view_refusal.hthr
target/release/heather check examples/javascript/view_setters.hthr
scripts/ecma-import/compare-viewcopy.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --group view-access --engine node
```

The [programs](../../scripts/ecma-import/viewcopy-cases.js) use two
views at different offsets. They check each hook's receiver, arity
and `"number"` hint. They also try forged receivers, throws, detached
buffers and an index already past the end. The
[comparison](../../scripts/ecma-import/view_copy_probes.py) takes its
right-hand sides from the engines. Each records the completion, the
sequence of calls and every final byte, including the distinction
between an attached empty buffer and a detached one.

The formal program uses the [actual method lookup and call](../../examples/javascript/view_callbacks.hthr)
for `Symbol.toPrimitive`. It specifies the [hook effects](../../examples/javascript/view_hooks.hthr)
as state transitions. Object creation, resizing and transfer **inside**
the fixture remain assumptions. The proofs check the
[successful copy](../../examples/javascript/view_copied.hthr),
[abrupt calls](../../examples/javascript/view_abrupt.hthr) and
[bounds errors](../../examples/javascript/view_refusal.hthr) against
the generated access algorithms. A [high-byte proof](../../examples/javascript/view_clean.hthr)
excludes NaN in both orders for the sample.

| Engine | Programs checked | Unsupported | Test262 runs passed | Unsupported runs |
|---|---:|---:|---:|---:|
| Chromium 156 | 286 | 0 | — | — |
| Firefox 153.5.1 | 286 | 0 | — | — |
| Node 24.22.3 and 26.15.1, each | 264 | 22 | 898 | 22 |
| SpiderMonkey 128.14 | 240 | 46 | 810 | 110 |
| QuickJS 2025-04-26 | 130 | 156 | 638 | 282 |

Each browser covers the 22 `document.all` cases missing from the shells.
The Test262 column covers 460 files run in strict and non-strict mode
at the [same pin](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/DataView/prototype)
as the getter tests. Each shell lacks at least the immutable-buffer
feature. Unsupported runs give a nonzero exit status. The pinned
release does not specify immutable buffers.
