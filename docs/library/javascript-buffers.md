# Which bytes can a buffer write change?

A two-byte write at offset 1 can change bytes 1 and 2. It preserves a
four-byte read starting at 3, even if that read interprets the bytes in
the opposite order. It can change a two-byte read starting at 2.

```js
const bytes = Uint8Array.of(0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70)
const view = new DataView(bytes.buffer)
const before = view.getUint32(3, true)
view.setUint16(1, 0xabcd, false)
view.getUint32(3, true) === before   // true
view.getUint16(2, false)            // 0xcd40
```

The [buffer proof](../../examples/javascript/local_buffer.hthr) works
at any offset, including unaligned ones. It applies at the point where
the caller has converted the arguments and established the bounds.
A JavaScript call also has to perform those conversions and check the
[view bounds](javascript-views.md). For example, a user-defined `valueOf` can run arbitrary code
before the write. The [two-view proof](javascript-views.md#writing-through-a-second-view)
checks a case where two such callbacks discard every byte and then
restore enough room for the write.

## From a specification step to a proof

The [source index](../../examples/javascript/README.md#array_bufferhthr)
links nine ECMA-262 operations to the
[generated definitions](../../examples/javascript/array_buffer.hthr).
The most useful entry points are `GetValueFromBuffer`, `SetValueInBuffer`
and `ArrayBufferByteLength`.

| Storage in the [model](../../examples/javascript/buffer_data.hthr) | Where the bytes come from | Length query |
|---|---|---|
| Attached ordinary buffer | A list of bytes owned by the buffer | Current list length |
| Detached ordinary buffer | No data block | Outside the operation's domain |
| Fixed shared buffer | A choice for a read event | Capacity of the shared block |
| Growable shared buffer | A choice for a read event | A separate read of an eight-byte block |

An optional limit records the presence of the ordinary buffer's
maximum-length slot, including after detachment. For a growable shared
buffer the data block has the maximum capacity. The length block has
its own identity. Passing the allocation bound alone does **not**
establish that an index lies inside a view's current extent.
[TypedArray lengths](javascript-views.md#how-many-whole-elements-fit)
count only whole elements after the offset. Two buffers of different
lengths can therefore give the same element count.

The code uses `None` for failed premises such as a detached buffer, an
insufficient range or a Number in a BigInt lane. These low-level
operations have assertions in the standard. A failed assertion here
does not specify a JavaScript exception. Successful writes return the
new storage and execution so the caller can continue with both.
An omitted byte order uses the surrounding agent's order.

The [reader](../../scripts/ecma-import/buffer_model.py) recognizes
complete patterns for the two storage paths. It binds each local at
its definition, checks the order and nesting of the steps, and reads
both Boolean arms of the tests. In the shared branch of a read, the
assertion about the block justifies passing it to
`GetRawBytesFromSharedBlock`. A buffer object and a shared block have
distinct interface types.

A [second reader](../../scripts/ecma-import/buffer_tree.py) checks
ESMeta's reconstruction against all 60 steps. It obtains the event
fields from JSON nodes and splits the proof into cases by storage
kind. Of 17 calls, 14 are structured invocations. Two lookups of the
current agent and the BigInt assertion are inside prose. These three
require separate checks. The shared constructor table and the
meaning of the storage types still need human review.

## Ordinary buffers

[`ArrayBuffer::roundtrip`](../../examples/javascript/buffer_roundtrip.hthr)
relates the two generated functions for every numeric input of the
required kind, every element type and every allowed choice of NaN
encoding. Its only size hypothesis is `i + t.row().size <= data.len()`.
The proof produces the exact payload and the new list. It shows that

- the new list has the same length as the old list,
- byte `i + j` equals payload byte `j` for every `j` in the payload,
- bytes before `i` and at or after `i + payload.len()` retain their values,
- the write preserves the buffer limit and candidate execution, and
- a read with the same effective byte order returns the
  [projected value](javascript-elements.md#through-the-bytes).

The projection matters. Writing `-1` through `Uint8` and reading it
back gives `255`. For a floating-point lane, a NaN payload can change
without changing the ECMAScript Number.

`ArrayBuffer::disjoint_read` lifts the byte result to an entire
in-bounds read. The read has its own element type, agent and byte
order. The two intervals may touch at an endpoint. The proof applies
the pointwise result at each index in the read window.

[`ArrayTrial::unique_buffered`](../../examples/javascript/array_buffer_trial.hthr)
connects this theorem to [one string, twelve readings](javascript-elements.md#one-string-twelve-readings).
Run a separate trial for each type. Each trial can pick its own
starting bytes, offset, optional order and agent, as long as the
element fits. The string `"-4295033089"` still separates all twelve
readings by `Object.is`. It is still the only spelling that minimizes
both UTF-16 length and absolute BigInt value among those that work.

## Shared buffers

On shared storage the algorithm records an event. A write does not
establish which write a later read sees. The model passes a
`ReadSource` to the read. For each event it supplies a list together
with a proof that the list has the requested length.

The [event laws](../../examples/javascript/buffer_events.hthr) specify
the following effects.

- The event goes at the end of the calling agent's list. Every other
  agent's list stays unchanged. The old length gives the event's ordinal.
  `SharedBlock::fresh` proves that two successive reads at the same
  location have distinct identities.
- A read adds exactly one chosen-value record referring to that event
  and the bytes it returned. A write leaves the chosen values alone.
- The `NoTear` bit depends on the access path and the order.

| Access path | Unordered | Sequentially consistent | Initialization via `SetValueInBuffer` |
|---|---|---|---|
| Unclamped Number integer, typed access | true | true | true |
| BigInt, typed access | false | true | false |
| Clamped, floating point or untyped access | false | false | false |

The [length theorem](../../examples/javascript/shared_buffer.hthr)
explains a subtle fourth case. A growable shared buffer reads its
length as a typed `BigUint64` at offset zero. Thus a sequentially
consistent length query sets `NoTear`, an unordered query clears it
and either query adds a read event. Reading a fixed shared length
adds no event. `length_bound` proves that the observed word is below
`2^64`. Establishing its relation to capacity takes information about
the writes that supplied the bytes.

[`ArrayBuffer::observed_write`](../../examples/javascript/shared_roundtrip.hthr)
gives the exact payload of the shared write event. **If** a subsequent
read chooses those bytes and uses the same effective order, the result
is the same projection as on ordinary storage. This is a conditional
statement about candidate executions. It does not assert that every
candidate is valid. The [validity conditions](https://tc39.es/ecma262/#sec-valid-executions)
also involve which writes a read sees, synchronization, coherence,
tear freedom and a memory order.

The [memory model](javascript-memory.md) discharges that hypothesis
when both accesses are adjacent events in one agent's valid history.
It also explains why two separate one-byte buffers test two different
uses of the phrase *in its memory range*.

## Reproduce the checks

From the repository root, with the release binary built, run

```sh
python3 scripts/ecma-import/translate.py --show GetValueFromBuffer
python3 scripts/ecma-import/translate.py --uses GetRawBytesFromSharedBlock
target/release/heather check examples/javascript/array_buffer_trial.hthr
target/release/heather check examples/javascript/shared_roundtrip.hthr
python3 scripts/ecma-import/test.py SourceMap Check.test_buffer_events_require_the_right_bytes_and_the_right_agent Check.test_buffer_comparison_compiles_changed_boolean_branches
```

The [edition review](javascript-design.md) checks the older inline
growability condition against the new helper and follows the renamed
agent record in the draft. The mutation tests check that altered rules
can type-check on their own and still fail the corresponding theorem.
One mutation merely turns off typed access for the eight-byte length
read. The decoded word can stay the same while the event is wrong.

## Can two writes by one agent be a race?

Under the wording of the [2026 race rules](https://tc39.es/ecma262/2026/#sec-races),
**yes**. Consider two ordinary typed writes to the first byte of a
shared block, made one after the other by one agent. The first event
happens before the second. The published predicates report both a race
and a data race for this pair. The [unmerged proposal #4021](https://github.com/tc39/ecma262/pull/4021)
reports neither.

This conclusion concerns two predicates over events. It does not
predict that a JavaScript engine can reorder the two writes. The proof
does not construct a full valid execution or settle the intended wording.

### The condition that changes the answer

Let `ab` mean that event A happens before event B. Let `ba` be the
converse. The source and the proposal use these guards.

| Relationship | `ab` | `ba` | Published `!(ab && ba)` | Proposed `!(ab \|\| ba)` |
|---|---|---|---|---|
| A before B | true | false | true | false |
| B before A | false | true | true | false |
| Unordered | false | false | true | true |

A valid execution requires a strict partial order. If both directions
held, transitivity would imply that A happens before itself, contrary to
irreflexivity. [`RaceCheck::asymmetric`](../../examples/javascript/race_laws.hthr)
proves this, which rules out the missing fourth row.

The first predicate also requires distinct events. It then accepts either
two writes with non-disjoint ranges, or a reads-from edge in either
direction. Call that combination a conflict. The proofs establish exact
conditions for the change.

- `literal` reduces the published race predicate to the conflict test.
- `race_difference` proves that the two tests disagree exactly on
  **ordered conflicts**.
- `data_difference` proves that the data-race predicates disagree
  exactly when the published one returns true and the events are ordered.

These laws apply to both directions of reads-from. A read-modify-write
counts as a write for the write test. Whether a read sees another event
is supplied by the execution.

### When do orders and widths matter?

For two writes at offset zero in the same block, the
[`two_writes` theorem](../../examples/javascript/race_writes.hthr)
starts from two generated `SetValueInBuffer` calls. It produces the
intermediate and final execution records, the two payloads and their
widths. It derives the order of the recorded events from their positions
in the agent's list. For any strict happens-before relation respecting
those positions, the outcomes are as follows.

| Both writes sequentially consistent? | Equal widths? | Published race | Published data race | Proposed race or data race |
|---|---|---|---|---|
| No | Either | Yes | Yes | No |
| Yes | Yes | Yes | No | No |
| Yes | No | Yes | Yes | No |

The widths matter because ECMAScript uses *overlapping* for **unequal**
ranges with a nonempty intersection in the same shared block. Equal
ranges are a separate case. Both are non-disjoint. The
[range proofs](../../examples/javascript/race_ranges.hthr) show that
the older inclusive upper endpoint and the newer exclusive one describe
the same set. For positive widths, two equal sets in the same block also
have the same starting index and width. Two empty sets convey no starting
index. Every element row has a positive width.

The [pair proofs](../../examples/javascript/race_events.hthr) cover
arbitrary intersecting writes in the same agent, including partial
overlap at different starting indices. `example_order` supplies a
strict order from the event positions alone. This witnesses the order
assumptions used by the example. Coherence and the other validity
conditions remain separate obligations.

### Checking the proposed change

[Races and Data Races](../../scripts/ecma-import/race_model.py) are two
prose algorithms. They have no abstract-operation headers, so the
operation inventory counts neither. The reader extracts the full rules
and their ordering premises from [2025](../../examples/javascript/race-2025.html),
[2026](../../examples/javascript/race-2026.html) and the
[draft](../../examples/javascript/race-draft.html). It follows the
bindings of the two events and the execution. It reconstructs each
nested branch, including what to do if the branch falls through. All
three editions produce the same two decision trees.

The [pinned hunk](../../examples/javascript/tc39-4021.patch) comes
from [the proposal's head](https://github.com/tc39/ecma262/commit/fd13c6a9ab8c472e498c2d016acdfa3515367cff)
against [its base](https://github.com/tc39/ecma262/commit/40ce6f206b5669e69bf010a38267ae24a2843404).
The reader checks the hash and requires the full old hunk including
context to occur exactly once in the draft. It applies the replacement
in memory and parses the result. The
[generated rules](../../examples/javascript/race_rules.hthr) retain both
race trees. Both use the unchanged Data Races tree.

```sh
python3 scripts/ecma-import/race_model.py
python3 scripts/ecma-import/test.py RaceTests Check.test_race_guard_and_partial_overlap_cannot_be_substituted
target/release/heather check examples/javascript/race_writes.hthr
```

## What happens when the length block cannot be allocated?

A fixed shared buffer of length `n` needs a single shared block. A
growable one of initial length `n` and maximum `m` needs a data block
of capacity `m` and a separate eight-byte block to hold `n`. The
second allocation can fail after the first one succeeds. The two
requests can even ask for the same number of bytes.

There is a problem with the published algorithm. In the
[2026 source](../../examples/javascript/allocation-2026.html),
`AllocateSharedArrayBuffer` step 9.3 passes the second block to
`SetValueInBuffer`. The latter expects an ArrayBuffer or a
SharedArrayBuffer. A block has no buffer slots. Both
[2025](../../examples/javascript/allocation-2025.html) and the
[draft](../../examples/javascript/allocation-draft.html) make the same call.

The [reader](../../scripts/ecma-import/shared_allocation.py) requires
exactly that argument error at that step. It checks the remaining
arguments and all the other calls. If a later edition fixes the
error, the test fails and the comparison needs review.

### An alternative length write

[tc39/ecma262#4023](https://github.com/tc39/ecma262/pull/4023) closed
without merging. Its [patch](../../examples/javascript/tc39-4023.patch)
replaces step 9.3 with a conversion to raw bytes and an explicit
sequentially consistent write. The hunk was checked against its
[base](https://github.com/tc39/ecma262/commit/40ce6f206b5669e69bf010a38267ae24a2843404)
and [head](https://github.com/tc39/ecma262/commit/faeb26871b246d811ef995109cc22ef51dad8911).
The comparison checks the digest and requires exactly one contextual
match per edition. Only the [alternative caller](../../examples/javascript/shared_allocation.hthr)
is executable. The [block creator](../../examples/javascript/shared_creation.hthr)
comes directly from the published rule. Neither is included in the main
operation count.

The [length proofs](../../examples/javascript/allocation_length.hthr)
check the bytes against `NumericToRawBytes`. The event is exactly what
`SetValueInBuffer` would append if given a buffer over that block. This
is an equality of effects. The alternative needs no extra object.
Decoding the bytes gives `n` modulo 2⁶⁴. If `n` is below 2⁶⁴, a reader
in the same agent cluster recovers `n` provided its chosen bytes are
the ones just written. Agents in a cluster share a byte order.

### Constructor effects and the event log

The [allocation proofs](../../examples/javascript/allocation_laws.hthr)
start with the constructor and a heap. The default intrinsic uses key
zero of the open `OtherProto` family. The caller supplies the prototype
lookup hooks, the first unused object and block identifiers, and a
state-dependent decision about each allocation. A successful lookup
may have run arbitrary code. The counts below start in its **returned**
state and stop before any error allocator runs.

| Path | New blocks | New writes | Result |
|---|---:|---:|---|
| `n > m` | 0 | 0 | RangeError before lookup |
| Prototype lookup throws | 0 | 0 | Propagate its exception and state |
| Data allocation fails | 0 | 0 | RangeError after ordinary object creation |
| Fixed, including explicit `~empty~` | 1 | `n` | Data and byte count in the new object |
| Length allocation fails | 1 | `m` | RangeError with data installed and length missing |
| Both allocations succeed | 2 | `m + 9` | Data, length block and maximum in the new object |

`interrupted` passes the exact intermediate state to the error allocator.
The [slot proofs](../../examples/javascript/allocation_slots.hthr) show
that this object cannot yet be projected to a buffer. They do not require
that a failed construction expose the partial object to JavaScript.

The [initialization loop](../../examples/javascript/allocation_events.hthr)
visits each byte once, in any order given by a bijection. It preserves
the old prefix of the event list. The [trace](../../examples/javascript/allocation_trace.hthr)
adds `m` zero writes on the data block, eight on the length block, then
one eight-byte write. Even a maximum of zero gives nine writes. Other
agents' lists and the chosen values are unchanged.

### Reproduce the comparison

`compare-esmeta.py` also checks the 28 source steps in the release.
ESMeta leaves four fragments as prose, including the initialization
loop header and the record lookup containing `AgentSignifier`. The body
of that loop is structured. Both signatures widen size parameters to
mathematical values. The source reader keeps the non-negative integer
requirements.

```sh
python3 scripts/ecma-import/shared_allocation.py
python3 scripts/ecma-import/test.py SharedAllocationTests Check.test_allocation_proofs_need_size_and_both_event_kinds
target/release/heather check examples/javascript/allocation_laws.hthr
```

To check complete sources, pass `--earlier`, `--source` and `--draft`
with the respective `spec.html` paths. Add `--write` to regenerate
the excerpts and the two generated files. Each supplied source is
checked against its full hash first.

## How many pairs are races during allocation?

**Eight**, for a successful growable allocation using the #4023 write
and the published predicates. **Zero**, for the same events and the
#4021 guard. Fixed allocation gives zero under either reading.

Count pairs of new writes once, in list order. As before, assume a
strict happens-before order extending the agent's order. Use empty
reads-from lists for plain writes. The specification constrains the
list contents for reads and read-modify-writes. Our comparison makes
the choice for ordinary writes explicit.

Number the events from zero just after prototype lookup. For maximum
capacity `m` the eight pairs have positions

```text
(m + k, m + 8)      0 ≤ k < 8
```

The first `m` events write distinct data bytes. The next eight write
distinct length bytes. The two blocks have different identities.
Only the last event touches any of those bytes again. It covers all
eight length bytes. This remains true when the written length is zero
and every payload byte is already zero.

[`SharedAllocation::exactly_eight`](../../examples/javascript/init_allocation.hthr)
connects the actual constructor result to the
[event at each position](../../examples/javascript/init_trace.hthr).
[`InitRaces::compare`](../../examples/javascript/init_outcome.hthr)
classifies every pair under the order and reads-from assumptions.
`witness` and `only` specialize to the strict order by position, and
give both directions of the enumeration with a unique inverse. This
is a classification of events in a candidate execution. It covers
the newly appended writes. Hardware race detectors have a different
contract.

```sh
target/release/heather check examples/javascript/init_allocation.hthr
```
