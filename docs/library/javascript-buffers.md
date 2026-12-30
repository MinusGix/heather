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
view. For example, a user-defined `valueOf` can run arbitrary code
before the write.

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
