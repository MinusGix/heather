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

## Can a fixed view look like a tracking view forever?

Yes. Try this on a host with resizable buffers.

```js
const b = new ArrayBuffer(8, { maxByteLength: 15 })
const fixed = new Float64Array(b, 0, 1)
const tracking = new Float64Array(b)

function observe(v) {
  const sizes = [v.length, v.byteLength, v.byteOffset]
  try { v.values() }
  catch (e) { return [...sizes, e.name] }
  return [...sizes, "valid"]
}

b.resize(0)
observe(fixed)    // [0, 0, 0, "TypeError"]
observe(tracking) // [0, 0, 0, "valid"]
b.resize(15)
observe(fixed)    // [1, 8, 0, "valid"]
observe(tracking) // [1, 8, 0, "valid"]
```

The three sizes agree at **every** attainable buffer length. Below
eight bytes the fixed view is out of bounds. The tracking view is
still in bounds but lacks a whole element. From eight to fifteen
bytes both expose exactly one element. A sixteenth byte would
distinguish them. Calling `values` already distinguishes them at zero
without reading any elements.

### Two sizes suffice

Fix a TypedArray kind of width `d` bytes and a common byte offset
`a`. Give the fixed view `k` elements and omit the count on the other
view. Write `end = a + k*d`. Compare the getter results as JavaScript
Numbers on an attached, variable-length buffer with cached byte count
`n`. Consider every `n` in `[lo, hi]` with `lo <= hi`, `end <= hi`
and `hi < 2^53`. The two observations use the same cached size.

[`TypedArrayName::two_sizes`](../../examples/javascript/typed_probes.hthr)
reduces the whole interval to two checks.

1. Try `hi`. Can the tracking view expose an extra whole element?
2. If `lo < end`, try `end - 1`. Can the tracking view still show a
   nonzero length or byte offset while the fixed view reports zeros?

[`equivalence`](../../examples/javascript/typed_probes.hthr) proves
that all three getters agree throughout the interval exactly when

```text
hi < end + d    and    (end <= lo  or  k = 0  or  (a = 0 and k = 1))
```

The last case explains the example. For a growable shared buffer
where the fixed view already fits at `lo`, only the upper bound matters.
For a resizable buffer take `lo = 0`. Both
[specializations](../../examples/javascript/typed_windows.hthr) follow
from the same theorem. [`Views::recover`](../../examples/javascript/typed_readings.hthr)
justifies recovering an exact count from a Number. The
[comparison](../../examples/javascript/typed_comparison.hthr) is
independent of buffer contents. Concurrent reads that see different
sizes need separate witnesses.

Now include the verdict of the bounds check used by `ValidateTypedArray`.
[`same_bounds_at`](../../examples/javascript/typed_verdict.hthr)
shows that the verdicts differ precisely on `a <= n < end`.
[`with_validation`](../../examples/javascript/typed_verdict.hthr)
therefore drops the one-element exception. The new condition is
`hi < end + d` and either `end <= lo` or `k = 0`.
[`ViewObjects::distinguishes`](../../examples/javascript/typed_distinction.hthr)
proves the actual `TypeError` and successful witness for the two views
at zero. The engine test uses `values()` to observe validation. Iterator
creation and subsequent calls to `next()` are outside this proof.

### Where the slots come from

The [reader](../../scripts/ecma-import/typed_create.py) checks all
25 steps of [`InitializeTypedArrayFromArrayBuffer`](../../examples/javascript/spec.html#sec-initializetypedarrayfromarraybuffer).
The [generated code](../../examples/javascript/typed_creation.hthr)
accepts a known TypedArray kind and an existing buffer. The target is
fresh. It returns the new slots to install on success, preserving the
state and the algorithm's lack of a JavaScript result. Prototype
selection, subclass construction and choosing an overload happen
before this entry point. A missing model witness remains distinct
from a thrown value.

The order matters. Convert the offset, check alignment, then remember
whether the buffer has fixed length. Convert a supplied length before
checking detachment and taking a sequentially consistent length
reading. A misaligned offset can suppress the second callback.
An aligned offset can detach the buffer and still let that callback
throw first. The [conversion laws](../../examples/javascript/typed_construct.hthr)
track the post-call state on both paths.

For a fixed buffer and an omitted count the source tests whether
`bufferByteLength - offset` is negative. Natural subtraction would
truncate a negative difference to zero. The reader compares the
operands first. The [ESMeta projection](../../scripts/ecma-import/typed_create_tree.py)
recovers the same guard from the two expression trees and checks
which variable held the difference.

[`ViewObjects::constructed`](../../examples/javascript/typed_built.hthr)
establishes the kind, backing buffer, alignment and coherent length
slots for every successful call. [`after_creation`](../../examples/javascript/typed_built.hthr)
then proves the 2025 and 2026 byte-length getters agree in **any**
later state, including after detachment. The proof covers the event
log as well as the returned value. The draft splits validation into
two procedures. The [edition comparison](../../scripts/ecma-import/view_editions.py)
checks the forwarding call and the body of `ValidateTypedArrayBounds`.

### Reproduce the constructor checks

```sh
scripts/ecma-import/compare-typedcreate.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --engine node --group typed-create
```

The [522 cases](../../scripts/ecma-import/typed_create_probes.py)
supply a buffer, conversion hooks and an optional later edit.
[Heather](../../examples/javascript/typed_fixture.hthr) calls the
translated constructor before installing a view or inspecting it.
The hooks model resize and detachment by supplying the changes to
the buffer. [Proof certificates](../../examples/javascript/typed_certificate.hthr)
may suggest intermediate slots, a heap and a witness. The proof must
establish each one and match the engine's result, callback trace and
buffer size at completion. Both Rust kernels replayed all 522 equations
with zero axioms.

| Engine | Matched | Missing feature |
|---|---:|---:|
| Node 24.22.3 and 26.15.1, each | 522 | 0 |
| Chromium 156 and Firefox 153.5.1, each | 522 | 0 |
| SpiderMonkey 128.14 | 477 | 45 |
| QuickJS 2025-04-26 | 154 | 368 |

The [Test262 group](../../scripts/ecma-import/shell_tests.py) covers
106 files in the ordinary and BigInt `buffer-arg` directories at
[3bdf15a6](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/TypedArrayConstructors).
Both Node versions and SpiderMonkey passed 212 runs each. QuickJS
passed 188 and skipped 24. These runs test the engines directly.

## Which indices survive a resize?

A pair of views can agree on every indexed read and write, yet
`byteOffset` and `values()` can tell them apart.

```js
const b = new ArrayBuffer(4, { maxByteLength: 5 })
const f = new Uint16Array(b, 2, 1)
const t = new Uint16Array(b, 2)
b.resize(2)
console.log(0 in f, 0 in t)           // false false
console.log(f.byteOffset, t.byteOffset) // 0 2
t.values()                            // an empty iterator
f.values()                            // throws TypeError
```

At sizes 0 and 1 both views are out of bounds. At 2 and 3 the
tracking view is valid but empty. At 4 and 5 both accept just index 0.
Even at maximum size the last byte cannot hold a second element.

Take the same element type, byte offset `a` and variable buffer. Let
`d` be the element width, `k` the fixed count and `end = a + k*d`.
For an inclusive interval `[lo, hi]` of byte lengths where `end ≤ hi`,
[`TypedArrayName::two_indices`](../../examples/javascript/typed_domains.hthr)
reduces agreement at every natural index and size to two comparisons.

1. At `hi`, try index `k`. Can the tracking view gain a whole element?
2. If `lo < end`, try index 0 at `end - 1`. Can the tracking view retain
   an element after the fixed view goes out of bounds?

The exact condition from `domain_iff` is
**`hi < end + d` and (`end ≤ lo` or `k ≤ 1`)**.
The second test is why the example works even at a nonzero offset.
These are mathematical indices. [`JSSize::usable`](../../examples/javascript/typed_indices.hthr)
connects them to Number inputs in the safe range. At this boundary
[`IsValidIntegerIndex`](../../examples/javascript/typed_elements.hthr)
already takes a Number. It rejects negative zero. In JavaScript `f[-0]`
uses the property key `"0"`, whereas `f["-0"]` supplies a different string.

[`same_get` and `same_set`](../../examples/javascript/typed_agreement.hthr)
lift the result to complete executions on the same machine and starting
heap. This includes shared memory events, the value or exception and the
resulting heap. For an attached buffer, every
[observed byte length](../../examples/javascript/typed_transfer.hthr)
must be in range and the buffer must have variable length. On a write
this premise applies **after** normal value conversion. Conversion can
resize the buffer, detach it or throw, even for an invalid index.
[`read_after_set`](../../examples/javascript/typed_alias.hthr) also
connects a successful write to a read through another in-bounds view
of the same local bytes and element type. It accounts for rounding and
preserves the bytes outside the write.

## Which string selects an element?

The string `"0"` selects element zero. Four other spellings illustrate
why it takes two tests to decide where a lookup goes.

| Key | Canonical numeric key | Possible element | Where lookup goes |
|---|---|---|---|
| `"0"` | +0 | 0 | Indexed access |
| `"-0"` | −0 | None | Indexed access |
| `"NaN"` | NaN | None | Indexed access |
| `"00"` | No | None | Ordinary property |
| `"0.0"` | No | None | Ordinary property |

[`CanonicalNumericIndexString`](../../examples/javascript/canonical.hthr)
handles `"-0"` first. It then parses the string as a Number, prints
that Number, and compares the UTF-16 code units with the input. A
canonical string stays on the indexed path even if the Number could
never identify an element. For example, a prototype property named
`"-0"` cannot rescue a miss. A Symbol goes directly to the ordinary path.

[`DecimalKey::key_iff`](../../examples/javascript/canonical_unique.hthr)
quantifies over **every JS string** and **every natural number below
2⁵³**. Parsing the string as a canonical numeric key and accepting
that Number as index `i` succeeds exactly when the input equals the
decimal spelling of `i`. This covers the key itself. The length check
still has to pass.

The forward direction uses the [inverse for exact binary64
integers](../../examples/javascript/typed_indices.hthr), including
the exclusion of negative zero. The other direction uses the
[decimal BigInt spelling](../../examples/javascript/radix_decimal.hthr)
to follow the actual string parser and its rounding rule. No allowed
choice beyond the twentieth significant digit can affect a safe index.
The result holds for every parsing policy and every extension of
[the index formatter](../../examples/javascript/decimal_keys.hthr)
to the other Numbers. The table describes ECMAScript's usual decimal
spelling. The theorem does not require a total implementation of that
formatter for unrelated Numbers.

[The three internal methods](../../examples/javascript/typed_methods.hthr)
use a [target](../../examples/javascript/typed_target.hthr) with a
proof that its identity selects these slots. For an indexed key,
`HasProperty` and `Get` ignore the prototype. `Set` with the target
as receiver calls `TypedArraySetElement` even if the index will be
invalid. With a different receiver the order changes. First test
validity. On a miss, return true. On a hit, call `OrdinarySet` with the
**original receiver**, starting from the state after the check.
[The proofs](../../examples/javascript/typed_keys.hthr) keep that
state because even a failed check can read a shared length.
Ordinary fallback uses the translated [ordinary
methods](../../examples/javascript/ordinary.hthr) with the caller's
own-property operations and prototype chain.

### An engine difference with a second receiver

The [Test262 runner](../../scripts/ecma-import/shell_tests.py) exercises
the public path to the three element operations, including the extra
rules for a distinct receiver in the [TypedArray Set internal
method](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L14780).

```sh
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --engine node --group typed-index
```

The 117 [Get, HasProperty and Set tests](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/TypedArrayConstructors/internals)
give 228 runs per shell including strict variants. All 24 failures
in this sample involve Set with a different receiver. A minimal example
needs neither a resize nor the harness.

```js
const a = new Uint8Array(0)
const receiver = {}
let calls = 0
const value = { valueOf() { calls++; return 1 } }
const result = Reflect.set(a, "0", value, receiver)
console.log(result, calls, Object.hasOwn(receiver, "0"))
```

| Shell | Passed | Failed | Unsupported | Example |
|---|---:|---:|---:|---|
| Node 26.15.1 | 224 | 0 | 4 | `true 0 false` |
| Node 24.22.3 | 212 | 12 | 4 | `true 1 false` |
| SpiderMonkey 128.14 | 212 | 12 | 4 | `true 0 true` |
| QuickJS 2025-04-26 | 160 | 0 | 68 | `true 0 false` |

[`TypedTarget::empty_other`](../../examples/javascript/typed_receiver.hthr)
proves that the result on `"0"` is true and the **entire heap** is
unchanged, for every element type on a local buffer, any value and
any distinct receiver. The only formatting premise is that positive
zero prints as `"0"`. `minus_other` proves the same conclusion on
`"-0"` without a length, memory or formatting premise. The array itself
as receiver still runs the value conversion. `own_throw` and
`minus_own` preserve its exception or the state it leaves behind.

```sh
python3 scripts/ecma-import/compare-typedreceiver.py --engine node --replay
```

The [fixture](../../scripts/ecma-import/typedreceiver-cases.js) varies
the constructor (`Uint8Array` or `BigInt64Array`), the sign of the
zero string, whether the receiver is extensible and whether `valueOf`
throws null. It records the completion, conversion count and final
own-property flag. The [model observation](../../examples/javascript/typed_receiver_probe.hthr)
uses the generated `Reflect.set` just as the engine does. The prediction
is independent of how the value and receiver objects implement their
methods.

Chromium 156, Firefox 153.5.1, Node 26.15.1 and QuickJS 2025-04-26
agreed on all 16 inputs each. Node 24.22.3 and SpiderMonkey 128.14
each differed on all 16. Node called `valueOf` and propagated the
throw in eight cases. SpiderMonkey created the property on extensible
receivers and returned false on the others. The runner proves the
16 predictions and an inequality for each of the 32 distinct
disagreements, then exits unsuccessfully if there is any disagreement.
These are separate from the Test262 counts above.

## Can one write identify an object?

Let `a` be any TypedArray and `r` any JavaScript value. This test uses
one public method, even when `a` is empty, detached, out of bounds or
backed by shared memory.

```js
function sameReceiver(a, r) {
  try {
    Reflect.set(a, "-0", Symbol(), r)
    return false
  } catch (e) {
    if (!(e instanceof TypeError)) throw e
    return true
  }
}
```

Use the standard intrinsics. [`TypedTarget::detect`](../../examples/javascript/reflect_oracle.hthr)
proves that the call throws **if and only if** `r` is `a`. The stronger
[`identity_test`](../../examples/javascript/reflect_identity.hthr)
describes the result and heap in both branches.

* The same receiver triggers conversion of the Symbol before testing
  the index. Both `ToNumber` and `ToBigInt` throw a TypeError. The heap
  is exactly the one returned by the error allocator.
* A different receiver forces an index check first. Negative zero is
  invalid for every length. The write returns `true` and leaves the
  entire heap alone. Even a revoked proxy works here because there is
  no attempt to inspect or mutate the other receiver.

The **String** `"-0"` is essential. A numeric `-0` turns into the key
`"0"` and can select a real element. An omitted final argument to
`Reflect.set` defaults to `a`. Explicit `undefined` stays distinct.
The wrapper above always supplies a fourth argument, even when the
caller omits `r`. The theorem is about the operation, without the
wrapper's lookup of globals or its `instanceof` check.

The three [generated procedures](../../examples/javascript/reflect.hthr)
first reject a primitive target. For an object target, a key conversion
can execute arbitrary code. [The dispatch proofs](../../examples/javascript/reflect_laws.hthr)
show that a successful conversion passes its resulting heap, key and
the selected receiver to the internal method. A throw propagates the
same exception and heap. The method never runs in that case. For the
literal String in this test, `Reflect.has` returns `false` and
`Reflect.get` returns `undefined`. Neither touches a prototype.
[`read_missing`](../../examples/javascript/reflect_oracle.hthr) proves
this for any canonical numeric key whose Number cannot be an index.

### Reproduce the identity test

```sh
python3 scripts/ecma-import/compare-reflectid.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group reflect
```

The [JavaScript probe](../../scripts/ecma-import/reflectid-cases.js)
crosses two element kinds with six view states and eleven receiver
choices. The [Heather probe](../../examples/javascript/reflect_id_probe.hthr)
starts after construction, detachment or resizing. It checks identity,
membership, a missing read, the write completion and whether the fresh
plain receiver gained a property. A sibling view over the same buffer
is a different object. The [sequence proof](../../examples/javascript/reflect_seen.hthr)
threads the state through all three operations. The error identity
comes from the supplied allocator. The probe treats the JavaScript
TypeError as that allocation and records an own property only for
the plain object where the fixture inspects it.

| Engine | Agree | Disagree | Unsupported |
| --- | ---: | ---: | ---: |
| Chromium 156 | 132 | 0 | 0 |
| Firefox 153.5.1 | 132 | 0 | 0 |
| Node 26.15.1 | 132 | 0 | 0 |
| QuickJS 2025-04-26 | 66 | 0 | 66 |
| Node 24.22.3 | 24 | 108 | 0 |
| SpiderMonkey 128.14 | 24 | 108 | 0 |

QuickJS lacked resizing and detachment in this run. Node 24 threw a
TypeError for all distinct receivers. SpiderMonkey 128 returned false
in 84 cases, created an own `"-0"` property in 12 and threw a TypeError
for the 12 revoked proxies. The older engines agree on those last 12
exceptions. That leaves 204 distinct alternative observations.
The runner checks all 132 predictions and proves each alternative
unequal to its prediction before reporting an engine disagreement.
An unsupported case never counts as agreement.

The four shells also passed both modes of all 39 pinned Test262 files
for [Reflect.get, Reflect.has and Reflect.set](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Reflect).
Those 312 runs exercise the engines separately from the Heather proofs.

## What can a descriptor tell us about deletion?

An element and an ordinary property on **the same object** can report
identical descriptors yet give opposite answers to `Reflect.deleteProperty`.
Try a NaN to see why the value comparison uses `Object.is`.

```js
const a = new Float32Array([NaN])
const k = Symbol()
const d = Object.getOwnPropertyDescriptor(a, "0")
Object.defineProperty(a, k, d)
const copy = Object.getOwnPropertyDescriptor(a, k)
Object.is(d.value, copy.value)  // true
d.configurable                 // true
copy.configurable              // true
Reflect.deleteProperty(a, "0") // false
Reflect.deleteProperty(a, k)   // true
Object.hasOwn(a, "0")          // true
Object.hasOwn(a, k)            // false
```

[Ordinary lookup](../../examples/javascript/own_lookup.hthr) copies the
attributes of a stored data or accessor property. Reading the descriptor
does not call the getter. [TypedArray lookup](../../examples/javascript/typed_own.hthr)
instead reads an element for a canonical numeric key. A numeric result
supplies the value and sets writable, enumerable and configurable to
`true`. The deletion rule for those keys only checks index validity.
It never consults the configurable flag.

[`TypedTarget::complement`](../../examples/javascript/typed_delete.hthr)
shows that deletion at any canonical numeric String has the same effects
as membership with its Boolean answer negated. This includes a detached
buffer and an out-of-bounds view. An unavailable memory observation stays
unavailable. For an object used as the key,
[`delete_after`](../../examples/javascript/typed_delete_effect.hthr)
uses the buffer state **after** conversion. A conversion that shrinks the
buffer can change which branch deletion takes.

[`configurable_but_present`](../../examples/javascript/typed_configurable.hthr)
starts with just one successful numeric `Reflect.get` at such a key.
From the same starting state, own lookup produces a complete data
descriptor and ends in the same state as the read. Membership returns
`true` and deletion returns `false`. Those two operations end in the
same state as each other. They can have a different event history from
the value read on a shared buffer.

[`same_descriptor`](../../examples/javascript/typed_twins.hthr)
compares that key with an ordinary key whose property already holds
an identical descriptor. For the [sequential experiment](../../examples/javascript/typed_copy_run.hthr),
a valid local view suffices. The proof decodes the actual byte window,
installs the ordinary copy, runs the two deletions and checks both
properties again. The installation is a raw write to a fresh Symbol
cell for fixture setup. The model observes internal descriptors
directly. The JavaScript wrappers `Object.defineProperty` and
`Object.getOwnPropertyDescriptor` are outside this proof.

### Run the copy experiment

```sh
python3 scripts/ecma-import/compare-typedcopy.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group typed-own
```

The [fixture](../../scripts/ecma-import/typedcopy-cases.js) uses all
twelve constructors, three byte fills and three layouts. Each view
starts one element into its buffer. A length-tracking view has a
partial trailing element for widths above one byte. Another fixed-length
view goes out of bounds when its buffer shrinks and comes back when
the buffer regrows. The [Heather inputs](../../examples/javascript/typed_copy_fixture.hthr)
start at those final buffer sizes. The all-ones fill gives a NaN in
every floating-point format. The fixture checks that fact separately
before comparing the descriptors.

The kernels checked 108 predictions. Chromium 156, Firefox 153.5.1,
Node 24.22.3 and Node 26.15.1 each matched all 108. SpiderMonkey
128.14 matched 99, skipping Float16. QuickJS 2025-04-26 matched 33,
skipping Float16 and resizable buffers. In total 564 observations
matched, 84 were unsupported and none disagreed.

The `typed-own` group adds 64 pinned Test262 files for
[GetOwnProperty and Delete](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/TypedArrayConstructors/internals).
The four shells passed 368 supported runs. QuickJS lacked detachment
for 40 runs and all four shells lacked immutable buffers for eight runs
combined. The `reflect` group also includes the 11 `Reflect.deleteProperty`
files. Both modes of all 50 Reflect files passed on all four shells.

## Can a successful definition leave no element?

An ordinary property [can be defined twice](javascript-descriptors.md)
with the same internal descriptor. Both calls return the same Boolean
and the second leaves every lookup unchanged. Try this with an indexed
element instead.

```js
const b = new ArrayBuffer(1, { maxByteLength: 1 })
const a = new Uint8Array(b)
let calls = 0
const d = {
    value: {
        [Symbol.toPrimitive]() {
            calls++
            b.resize(0)
            return false
        }
    }
}

const first = Reflect.defineProperty(a, "0", d)
const second = Reflect.defineProperty(a, "0", d)
// [first, second, calls, Reflect.has(a, "0")] is [true, false, 1, false]
```

1. The [generated definition](../../examples/javascript/typed_own.hthr)
   checks the index while the view still has one element. It accepts
   the descriptor and calls `TypedArraySetElement` with the value object.
2. Converting that object shrinks the buffer. The assignment helper
   checks the index **again** on the resulting heap. It finds no element
   to write and returns normally. The definition returns `true`.
3. The second definition finds no element on its **first** check.
   It returns `false` without calling the hook.

[`changed_during_definition`](../../examples/javascript/typed_define_effect.hthr)
proves this pair of results for every accepted value descriptor whose
conversion ends with an invalid index and an effect-free validity check.
The heap after each call is exactly the one left by conversion. That
rules out a stray write to an ordinary property as well as a byte write.
The [more general rule](../../examples/javascript/typed_definition.hthr)
passes the state of the first check to the assignment. A shared buffer
can record a length read there.

A rejection can happen even with a live index. The element reports
`configurable: true`. Asking to set it to `false` is forbidden. The same
goes for `writable` and `enumerable`. An accessor field also suffices to
reject, even `get: undefined`. The [flag proof](../../examples/javascript/typed_limits.hthr)
explains why omitting all three flags works. If a definition is refused
or supplies no value, [no value conversion runs](../../examples/javascript/typed_quiet.hthr).
A Symbol or a noncanonical numeric spelling goes to
[ordinary definition](../../examples/javascript/property_store.hthr).

### Reproduce the two definitions

```sh
python3 scripts/ecma-import/compare-typeddefine.py --engine node --replay
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group typed-define
```

The [fixture](../../scripts/ecma-import/typeddefine-cases.js) uses all
twelve element types. It detaches a fixed buffer or shrinks a resizable
buffer under a tracking or fixed-length view. The callback either
returns `false`, convertible to both `0` and `0n`, or throws `null`
after the same edit. The caller catches the exception before trying
again. Seven more descriptors per type exercise [the paths that need
no conversion](../../examples/javascript/typed_define_quiet.hthr).

[The observation proof](../../examples/javascript/typed_define_probe.hthr)
checks both outcomes, the call count, the receiver and number hint,
and membership after the second attempt. It follows the actual
[primitive conversion](../../examples/javascript/typed_define_call.hthr).
The fixture supplies the callback's buffer edit and the plain descriptor
as an internal record. The theorem begins after reading the descriptor
object. A getter on that object could run even on the second attempt.

Both Rust kernels checked all 156 predictions. Chromium 156, Firefox
153.5.1 and both Node versions matched all 156 each. SpiderMonkey
128 matched 143 and QuickJS matched 77. The latter two shells lacked
Float16, and QuickJS also lacked detachment and resizing. All 844
supported observations agreed. At least one engine exercised each
case.

The `typed-define` group covers 55 pinned [Test262 files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty).
Across the four shells 416 runs passed. QuickJS lacked detachment for
16 runs. All four shells lacked immutable buffers for eight runs combined.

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
