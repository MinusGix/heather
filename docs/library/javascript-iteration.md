# When does a JavaScript loop finish?

A Set can stay at size one after every callback and still run forever.
Here is a finite version of the experiment.

```js
const s = new Set([NaN]);
let calls = 0;
s.forEach(value => {
  if (++calls <= 8) {
    s.delete(value);
    s.add(value);
  }
});
console.log(calls, s.size); // 9 1
```

Why the ninth call? Deleting a key leaves a hole. Adding the same key
puts it at the end. The loop has already advanced past the old row.
Every reinsertion creates another row in front of the cursor. If the
callback always reinserts, the length check always finds another row.

[`RepeatKey::forever`](../../examples/javascript/visit_repeat.hthr)
proves this for **every** JavaScript value. Start with an empty Set and
use the translated `add` to insert the value. The proof builds a callable
closure using the translated `delete` and `add`. For every natural number
`n` the following hold after `n` inspections.

- The observation is still pending at row `n`.
- The first `n` rows are holes. The next row contains the canonical key,
  including `+0` for a supplied `-0`.
- The translated size getter returns the Number for one. There is no
  result, normal or abrupt, at any finite bound.

`RepeatKey::once` isolates the role of `delete`. On the same singleton
row, a closure that only adds the key calls `add` once. The next
inspection returns `undefined` with the heap unchanged.

The proof concerns the specification's unbounded lists and the chosen
callback. An engine can run out of resources. The comparison programs
always stop reinserting or throw a sentinel.

## Two readings of the source

The [Map](https://tc39.es/ecma262/2026/#sec-map.prototype.foreach) and
[Set](https://tc39.es/ecma262/2026/#sec-set.prototype.foreach) methods
supply different argument lists. A Map calls `callback(value, key, map)`.
A Set calls `callback(value, value, set)`. Both validate the receiver's
slot before checking callability, even on empty collections. The default
`thisArg` is `undefined`. A successful return value is ignored. A throw
ends the walk with the side effects already made.

```sh
scripts/ecma-import/translate.py --show Map.prototype.forEach
scripts/ecma-import/translate.py --uses Call
target/release/heather check examples/javascript/visit_counted.hthr
```

The [reader](../../scripts/ecma-import/visit_model.py) checks the
initial length, indexed read, increment, live-entry guard, call and
length refresh. It reads the order of the three arguments directly.
The separate [call audit](../../scripts/ecma-import/check_calls.py)
checks the elements of list literals. On an indexed Map entry the two
fields are live together. The constructor of `Row` enforces this in Heather. A row has both
fields or neither.
The audit drops the pairing when a field is assigned. For either
collection it records step 7.3 as evidence for both callback arguments.

The [generated loop](../../examples/javascript/visits.hthr) looks up
`entries[index]` once per step. An absent index ends the walk. A hole
only advances the cursor. A live row issues a call and resumes in the
heap supplied with the reply. The loop never restarts after a clear.

The [second model](../../examples/javascript/visit_counted.hthr) keeps
the specification's `numEntries` and tests `index < numEntries` before
reading a row. Its state carries the equality between that saved count
and the current length. A skipped row keeps the same count. A successful
callback refreshes the count and an abrupt one transfers control to the
exit. An out-of-bounds read is unrepresentable.

`Visit::map_bisim` and `set_bisim` prove that these two executions agree
after the receiver and callback checks succeed. At every finite depth
their interaction trees have the same returns, silent steps, requests
and continuations under **all** replies. This includes a callback that
replaces the entire heap. Both readings use the same values, row
representation and event interface. The proof covers the loop
optimization. The translation of the source sentences into those
operations still needs review.

Two tests change the order of the Map arguments or retain the original
heap after the callback. The generated definitions still type-check.
Both changes break the [step laws](../../examples/javascript/visit_laws.hthr).

## Three ways to reason about callbacks

1. **No bound.** [`Visit::tree`](../../examples/javascript/traversal_data.hthr)
   unfolds a cursor into an interaction tree. A request carries the
   callback, receiver, argument list and current heap. `Visit::run`
   answers requests through the translated `Call`. Each inspection
   consumes one step, including a hole or a return. `More(c)` keeps
   the next cursor, and `Returned(out)` contains the result and heap.
   `split` proves that pausing and resuming is exact. `stable` and
   `unique` give persistence and uniqueness of completed runs.
2. **Bounded growth.** [`Visit::enough`](../../examples/javascript/visit_bound.hthr)
   takes a state invariant that bounds the length including holes by
   `N`. If each successful callback preserves the invariant, `N + 1`
   inspections suffice. The result is `undefined` or a throw. No
   invariant is required after a throw. `completed` needs only that
   successful callbacks never increase the length.
3. **Preserved suffix.** [`map_snapshot` and `set_snapshot`](../../examples/javascript/visit_snapshot.hthr)
   allow arbitrary edits to current and earlier rows. If the contents of
   every later index, including absent ones, survive a successful call,
   the traversal agrees with a fold over the initial list, holes and all.
   Each call sees the preceding call's effects. A throw ends the fold in
   the throwing heap. Appending or overwriting a future value can invalidate
   the hypothesis.

An individual callback is an input to the semantics and supplies a
normal or abrupt completion with state. Nontermination here means an
unbounded sequence of calls or steps in the traversal. Divergence inside
one call, JavaScript parsing, job scheduling and collection constructor
semantics remain separate work.

## Running the comparisons

```sh
scripts/ecma-import/compare-collections.py --for-each --engine node --replay
scripts/ecma-import/compare-collections.py --for-each --engine node --test262 target/ecma/test262
```

The [driver](../../scripts/ecma-import/visit_probes.py) supplies finite
scripts to [real intrinsics](../../scripts/ecma-import/collection-cases.js)
and to [Heather](../../examples/javascript/visit_observations.hthr).
Compare the receiver and all three arguments for each call, the ordered
contents of both collections, the final completion and error allocations.
For a long run, the driver proposes intermediate heaps. Each
[checkpoint](../../examples/javascript/visit_steps.hthr) must prove a
single generated transition by reduction. Repeated use of `split` ties
them to the original computation. A suspended result cannot satisfy
an equation with a completed run.

All 224 inputs agreed on QuickJS, SpiderMonkey 128, Node 24 and 26,
Chromium 156 and Firefox 153. Both Rust checkers replayed all the
equations. The four script shells also passed 36 Map and 64 Set runs
from the 52 [pinned Test262 files](javascript-collections.md#how-to-compare-real-calls).
Those independent tests exercise the engines. They do not turn a test
program into a proof.
