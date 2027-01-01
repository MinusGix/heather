# How often can one disposer run?

Try this example in a JavaScript engine with explicit resource management.
The getter records registration. The function it returns records each call.
The third declaration has no method to call.

```js
async function example() {
  const trace = []
  const token = Symbol()
  const first = { [Symbol.dispose]() { trace.push("sync") } }
  const second = {
    get [Symbol.asyncDispose]() {
      trace.push("get")
      return function () { trace.push("async"); throw token }
    }
  }
  try {
    using a = first
    await using b = second
    await using c = null
    trace.push("body")
  } catch (e) {
    trace.push(e === token ? "original" :
      e instanceof SuppressedError && e.error === token &&
        e.suppressed === token ? "twice" : "other")
  }
  return trace
}
example().then(console.log)
```

| Source of the result | Trace |
| --- | --- |
| Draft algorithm with those three entries | `get, body, async, sync, original` |
| Node 24.22.3 and 26.15.1 | `get, body, async, async, sync, twice` |
| QuickJS 2026-06-04 | `get, body, async, sync, original` |

Removing either `using a` or `await using c` makes the two Node versions
call the throwing method once. Replacing `null` with `undefined` keeps
the discrepancy. The same getter runs only once in every case.

## A stack in registration order

[`DisposeResources`](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L7318-L7362)
is from the draft. The [excerpt](../../examples/javascript/disposal-draft.html)
includes the resource record table and the definition of a
`SuppressedError` instance. It has separate pins for the full document
and the selected bytes. This operation is outside the 2026 release count.

```sh
scripts/ecma-import/disposal.py --show
scripts/capped target/release/heather check --root examples/javascript examples/javascript/disposal_laws.hthr
```

The [reader](../../scripts/ecma-import/disposal.py) binds the variables
at their introducing steps. It checks which completion each test and
each read of `[[Value]]` refers to. The five Boolean assignments and
two property names come from the text. A different known literal changes
the generated definition. An unrecognized loop or call stops translation.

The [generated loop](../../examples/javascript/disposal.hthr) takes a
finite list of resources and the completion of the body. An async entry
with no method records a nullish initializer. It can require waiting even
though it cannot throw. A registered method has its original receiver,
which can be `undefined` for a supplied callback.

[`all_called`](../../examples/javascript/disposal_order.hthr) proves the
exact list of method and receiver pairs on every complete path through
the loop. Reverse the registration list and omit entries without a
method. Repeated registrations each count. The theorem does not deduplicate
methods or receivers. A call, await or allocation can return a different
answer on every visit. [`successful`](../../examples/javascript/disposal_order.hthr)
preserves the entire incoming completion when all calls and awaits succeed,
including a labelled transfer or an earlier throw.

## A throw before await

For the three entries in the example the loop works backwards.

1. The nullish entry sets `needsAwait`.
2. The async method throws before returning a value to await. The loop
   saves the exception. It has already consumed that record.
3. Before calling the synchronous method the loop awaits `undefined`
   and clears `needsAwait`. A successful call leaves the exception intact.

If the async method returns a rejected promise instead, the loop performs
an await on its result. The rejection becomes the new error. `hasAwaited`
is now true, so the next call needs no extra wait.
[`immediate` and `rejected`](../../examples/javascript/disposal_timing.hthr)
show the state passed to the synchronous method in the two cases.

[`must_wait` and `may_wait`](../../examples/javascript/disposal_wait.hthr)
give exact criteria for a suspension, counting only awaits in this loop.
They quantify over possible replies from the environment. In particular,
an async method can throw immediately or return normally.

| Question | Necessary and sufficient condition |
| --- | --- |
| Can some path suspend? | At least one async entry, with or without a method |
| Must every path suspend? | At least one async entry without a method |

Two adjacent nullish entries share one wait. A synchronous method between
them can require two waits. The first wait on `undefined` clears
`needsAwait` without setting `hasAwaited`. The [proofs](../../examples/javascript/disposal_timing.hthr)
distinguish these transitions.

## Counting failures and wrappers

[`Balance`](../../examples/javascript/disposal_counts.hthr) gives a
conservation law. Count a throw as one and any other completion as zero.

> Cleanup failures + incoming throw = wrappers allocated + outgoing throw

A failure is a throwing call or a rejecting await. If there are none,
the original completion survives. Otherwise the result is a throw.
With an incoming throw, every failure creates a wrapper. With any other
incoming completion, the first failure replaces it directly. Each later
failure creates a wrapper. Even equal exception values occupy separate
positions in the chain.

The [interpreter](../../examples/javascript/disposal_run.hthr) threads
a store through calls, awaits and construction of the new error.
[`follows`](../../examples/javascript/disposal_laws.hthr) proves that
every terminating interpretation gives a path counted by these laws.
The [interaction tree](../../examples/javascript/disposal_inputs.hthr)
also lets a caller pause at any request. This is a model of the loop.
The caller still supplies the registrations, the behavior of user code,
and promise settlement. The [ordinary heap](#how-the-wrappers-are-built)
provides a concrete implementation of suppression.

## Independent extraction

Use [ESMeta 0.7.3](https://github.com/es-meta/esmeta/tree/9066adf1edefd5d7e8dbc6eaa878242bb591cc2b)
with a separate checkout of the draft at
`db75a09a00ea648ad4e66657162e7b43f21922f8` under `$ESMETA_HOME/ecma262`.

```sh
scripts/ecma-import/disposal.py --draft "$ESMETA_HOME/ecma262/spec.html"
"$ESMETA_HOME/bin/esmeta" extract -extract:log
scripts/ecma-import/disposal_tree.py "$ESMETA_HOME/logs/extract" --replay
```

The [second reader](../../scripts/ecma-import/disposal_tree.py) checks
the revision, signature, source steps and every field of the extracted
JSON tree. It projects both property names and each flag independently.
Heather checks its equations for entry, iteration, completion, method
calls, awaiting, and replacement or suppression of a throw. Both
readers share the resource and interaction types. The second reader
checks the translation, while the engine observations check real calls.

## Which order do the errors come back in?

```js
const stack = new DisposableStack()
const calls = []
for (const tag of ["a", "b", "c"]) {
  stack.defer(() => { calls.push(tag); throw tag })
}
try {
  stack.dispose()
} catch (e) {
  console.log(calls)                                         // ["c", "b", "a"]
  console.log(e.error, e.suppressed.error, e.suppressed.suppressed) // a b c
}
```

Each new failure goes on the outside of the previous exception.
Following `suppressed` from the final exception therefore undoes the
reversal of the call order. This works even if every callback throws
the same value.

[`recover_last`](../../examples/javascript/suppressed_callbacks.hthr)
proves this for **any nonempty finite list** of callbacks that simply
throw their captured values. If a throw was already pending,
`recover` gives all the registered values in order followed by that
original exception. It includes the empty list case. The proof starts
at `DisposeResources` with the callbacks registered. In the example
`defer` and `dispose` supply the inputs to that operation.

The [reader](../../examples/javascript/suppressed_read.hthr) takes the
expected number of wrappers. It reads both own properties at each step
through ordinary `Get`, with arbitrary hooks for getters and allocation.
The final heap remains unchanged. Stopping at the correct depth matters.
A callback can itself throw a `SuppressedError` as a value.

### How the wrappers are built

The draft asks for a new [ordinary instance](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L32610-L32612).
Creation does not look up the replaceable global `SuppressedError`
constructor. [`allocation`](../../examples/javascript/suppressed_store.hthr)
justifies the handler's response to every suppression request by an
execution of `OrdinaryObjectCreate` and two
[non-enumerable definitions](javascript-descriptors.md#when-can-we-hide-a-property).
The fresh object has the realm's intrinsic prototype in its prototype
slot and `undefined` in `[[ErrorData]]`. The
[space proof](../../examples/javascript/suppressed_error.hthr)
keeps fresh identities available after the writes. It also preserves
every earlier object.

| Own key | Value | Writable | Enumerable | Configurable |
| --- | --- | --- | --- | --- |
| `error` | New failure | Yes | No | Yes |
| `suppressed` | Previous exception | Yes | No | Yes |

The [shape proof](../../examples/javascript/suppressed_fields.hthr)
shows these are the only own keys in the specified construction, in
this order. There is no own `message`. The
[enumeration proof](../../examples/javascript/suppressed_enumeration.hthr)
uses `EnumerableOwnProperties` for all three modes. It skips the two
hidden keys without running a getter or allocating a pair. Engines may
add diagnostic properties such as `stack`. The proofs describe the
specified fields before any user edits.

```sh
scripts/capped target/release/heather check --root examples/javascript examples/javascript/suppressed_callbacks.hthr
scripts/capped target/release/heather check --root examples/javascript examples/javascript/suppressed_enumeration.hthr
```
