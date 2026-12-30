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

Only the two numeric getters change under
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

## Reproduce the comparison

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
47 steps. Its type for `GetViewByteLength` and its assertion about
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
