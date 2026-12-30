# Can a write change the other buffer?

```js
function trial(x) {
  const a = new Uint8Array(new SharedArrayBuffer(1))
  const b = new Uint8Array(new SharedArrayBuffer(1))
  b[0] = x
  return [a[0], b[0]]
}
trial(7)   // [0, 7]
```

The two cells share the integer offset 0. They have different backing
blocks. Does testing whether a byte belongs to a write's **memory range**
also test which block it belongs to?

This matters even with one agent. The [definition of memory range](https://tc39.es/ecma262/2026/#sec-memory-model-fundamentals)
gives a set of integers and explicitly checks the block when defining
equality, overlap and disjointness of *two ranges*. Two other clauses
test membership of *one integer* in a range.

1. [reads-bytes-from](https://tc39.es/ecma262/2026/#sec-reads-bytes-from)
   requires a source write covering the read's byte index plus the byte's
   position in the read.
2. [Coherent Reads](https://tc39.es/ecma262/2026/#sec-coherent-reads)
   excludes a source if an intervening write covers that byte.

We can ask what either test means independently. `Memory::literal` uses
membership in the set of integers in both places. `Memory::local` requires
the same block as the read as well. The second reading is an explicit
interpretation in this experiment. Neither the importer nor a correction
silently inserts it into the first.

## The four readings

Label the five events in order. The last read is a control to verify
that the write took effect.

| Position | Event | Byte |
| --- | --- | --- |
| 0 | Initialize A | 0 |
| 1 | Initialize B | 0 |
| 2 | Store in B | `x` |
| 3 | Load from A | `y` |
| 4 | Load from B | `z` |

[Heather proves](../../examples/javascript/two_reads.hthr) exactly
which earlier position can supply A. The [control theorem](../../examples/javascript/two_control_laws.hthr)
proves that appending event 4 preserves every choice for A and forces
the control's source to be 2. The table holds for **every byte** `x`.

| Source test | Intervening write test | Permitted sources for A | Possible ordered results |
| --- | --- | --- | --- |
| Offset | Offset | 2 | `[x, x]` |
| Block and offset | Block and offset | 0 | `[0, x]` |
| Block and offset | Offset | None | None |
| Offset | Block and offset | 0, 1, 2 | `[0, x]` or `[x, x]` |

With a block test only at selection, A's initialization is the only
candidate. B's later writes then disqualify it. With a block test
only on intervening writes, B's writes cannot disqualify any candidate.
The absence of an answer in the third row is a consequence of mixing
the two definitions in this fragment.

At `x = 0` the two consistent readings yield the same Numbers from
different sources. [`TwoBlocks::agree`](../../examples/javascript/two_bridge.hthr)
proves the converse too. That leaves **255 distinguishing inputs**.
The observation alone cannot distinguish the second and fourth rules
when both permit `[0, x]`. Seeing only that pair in a test does not rule
out a model that also permits `[x, x]`.

## What connects the table to JavaScript?

[`TwoBlocks::store` and `load`](../../examples/javascript/two_operations.hthr)
start with two fresh one-byte blocks. The generated block initializer
writes the zeros. `SetValueInBuffer` encodes the Number into the byte
in B. `GetValueFromBuffer` decodes the bytes chosen for A and B.
[`TwoBlocks::matches`, `values` and `checked_get`](../../examples/javascript/two_observed.hthr)
connect the five events and both chosen-value records to the results,
including the event lists of other agents. `control_witness` constructs
a pair of read observations for every permitted source. This works for
either byte order. The proof starts at the buffer operations with
converted arguments. The JS constructor calls, property syntax and
host isolation are part of the experiment outside that boundary.

[`TwoBlocks::reflects`](../../examples/javascript/two_verdicts.hthr)
proves that each bit in the executable verdict means that a valid source
assignment **exists** for that pair of observed bytes. Heather reduced all
256 distinct verdicts. QuickJS, SpiderMonkey, two Node versions,
Chromium and Firefox each returned `[0, x]` in all 256 cases. All
1,536 runs agree with the block-aware interpretation. One per engine
agrees with the offset-only interpretation. These observations distinguish
readings of the text. They do not establish the behavior of every
implementation or the committee's intent.

## From one read to an arbitrary history

A [line](../../examples/javascript/memory_trace.hthr) is a finite list
of an agent's plain shared reads and writes. Positions identify events.
Use `WellFormed` to check the agent, ordinals, widths, bounds, payload
sizes and event kinds. A source assignment names one write per read
byte. The chosen values are independent inputs. The model takes empty
source lists for plain writes. The text gives the function a larger
domain than the events constrained by its read rules.

The [generated relations](../../examples/javascript/read_relation.hthr)
and [validity tests](../../examples/javascript/memory_valid.hthr)
give proof obligations on these inputs. The host supplies the empty
order, and there are no agent-added synchronization edges. Atomically
ordered reads and writes are included. No other agents, host events,
explicit synchronization events or read-modify-write events are present.

- [`Memory::characterization`](../../examples/javascript/memory_order.hthr)
  proves that a strict happens-before order exists exactly when the
  added edges respect list order. Agent order already compares every
  pair. This forces the memory order too.
- [`Memory::latest`](../../examples/javascript/memory_latest.hthr)
  turns the selection and coherence rules into one test per byte.
  For the consistent rules the source is the last earlier write
  covering that location. [`chosen_byte`](../../examples/javascript/memory_bytes.hthr)
  obtains the byte at the correct offset within its payload.
- [`Memory::prefix_valid`](../../examples/javascript/memory_restrict.hthr)
  proves every prefix of a valid line stays valid, including the
  sequential consistency and tear conditions. [`Memory::determined`](../../examples/javascript/memory_determined.hthr)
  proves any two valid lines with identical events through a read give
  that read the same bytes under a fixed consistent rule. The choice
  functions and suffixes can differ.
- [`ArrayBuffer::last_write`](../../examples/javascript/read_latest.hthr)
  discharges the read-source hypothesis of the [shared round trip](javascript-buffers.md#shared-buffers)
  for adjacent accesses to the same range in such a line. The law
  covers all twelve element kinds at the same effective endianness.
  It assumes a valid observation of the two events. A candidate alone
  provides no such guarantee.

## How to reproduce it

From the repository root with a release build and an engine supporting
`SharedArrayBuffer`, run

```sh
python3 scripts/ecma-import/memory_model.py
python3 scripts/ecma-import/compare-memory.py --engine node --replay
```

Repeat `--engine` for multiple shells. The browser runner accepts
`--chromium` and `--firefox` paths with the [web comparison setup](javascript-web.md).
It supplies its own isolated document with COOP and COEP headers and
runs the cases offline. The verdicts go to `target/ecma/memory_reads.hthr`.

The [reader](../../scripts/ecma-import/memory_model.py) compares the
[2025](../../examples/javascript/memory-2025.html),
[2026](../../examples/javascript/memory-2026.html) and
[draft](../../examples/javascript/memory-draft.html) excerpts. Pass
`--earlier`, `--source` and `--draft` with the full pinned files to check
the extraction. The five named operations are supplemental. They do
not increase the main algorithm count. The [ESMeta cross-check](../../scripts/ecma-import/memory_tree.py)
reconstructs their 28 steps, including 11 prose fragments and three
structured calls. ESMeta widens the byte index to a mathematical value.
We check the non-negative signature in the source reader.

The 2025 and 2026 synchronization rules refer to a missing
`[[HostSynchronizesWith]]` field of a candidate execution. The reader
reports that diagnostic and checks the [first hunk](../../examples/javascript/tc39-3806.patch)
of [merged tc39/ecma262#3806](https://github.com/tc39/ecma262/pull/3806)
against the draft. That correction uses the host-provided relation.
The proofs use its empty instance here. This correction is separate
from the question about membership in a memory range.
