# Which error survives closing an iterator?

This loop throws `"body"` and closes the iterator. The call to `return`
throws too. Run it in a JavaScript console to see both effects.

```js
const seen = []
const xs = {
  [Symbol.iterator]() { return this },
  next() { return { value: undefined, done: false } },
  get return() {
    seen.push("get return")
    return function () { seen.push("call return"); throw "close" }
  }
}
try {
  for (const value of xs) { seen.push(value); throw "body" }
} catch (e) { seen.push(e) }
seen  // [undefined, "get return", "call return", "body"]
```

Change `throw "body"` to `break`. The last entry becomes `"close"`.
If the close function returns a primitive, `break` produces a `TypeError`,
while the throwing body still gives `"body"`. A missing `return` method
skips the call entirely.

The [close proof](../../examples/javascript/iterator_close.hthr) covers
the iterator operation for arbitrary state and arbitrary outcomes of
property reads and calls. The loop above supplies the incoming completion.
Its syntax and control flow are outside this proof.

## Follow one saved result

From a checkout with Heather built, run

```sh
scripts/ecma-import/translate.py --show IteratorNext
scripts/ecma-import/translate.py --uses Call
scripts/capped target/release/heather check examples/javascript/iterator_order.hthr
```

The [2026 text](https://tc39.es/ecma262/2026/#sec-iteratornext)
calls the saved next method with the iterator as receiver. Step 1.1
passes no argument, while step 2.1 passes a singleton list even when
the supplied value is `undefined`. Each saves the result through
`Completion`. The branches join at step 3. A throw sets `[[Done]]`
and returns the exception at 3.2. This is why the normal unwrap
`! _result_` in step 4 is safe. Both unwrappings read a local.
Neither repeats the call.

The [source reader](../../scripts/ecma-import/iterator_model.py) binds
the two results to the same fresh name, checks the throw test and
follows each return. The [index](../../scripts/ecma-import/source_map.py)
links the unwrap to its possible producers using the original nested
step numbers. The two `!` reads include the test and return that justify
them. Across these twelve rules there are 26 calls, seven captured results
and ten reads with `?` or `!` on a local. The enclosing `Completion`
and its argument count as two calls. A marker on a nested argument
belongs to that argument alone.

The [ESMeta reader](../../scripts/ecma-import/iterator_tree.py)
checks all fields of a second syntax tree, then emits its own equations
for the generated functions and their continuations. It checks the
argument list, call order, saved variables, flags, primitive result
guards and the direction of the close loop. Changing a recognized
`[[Done]]` literal changes the equation. An unfamiliar shape stops
translation. The two readers share Heather's value and effect model.

## Reading a result object

An [Iterator Record](../../examples/javascript/iterator_inputs.hthr)
contains an object identity, the value read from `"next"` and a Boolean
`done`. Its method can be non-callable. `GetIteratorDirect` saves the
value and defers that check to `Call`. The state during a step is a pair
of the record and an arbitrary store. Code invoked by getters can change
the store. Throwing preserves the store and any changes to the record.

[`cached` and `observed`](../../examples/javascript/iterator_order.hthr)
expose the state passed between the factory call, next-method lookup,
the next call and the `"done"` getter. The next call uses the saved
method even if the property has since changed. `observed` applies the
imported `ToBoolean` with the caller's host.

[`step_value_exact`](../../examples/javascript/iterator_step.hthr)
equates the generated steps with a sequence of ordinary reads followed
by one update to the record. There is no assumption that getters are
pure or that `done` was initially false.

| Outcome | Last user-code operation | Record after the step | Result |
|---|---|---|---|
| Next call throws | Call | Done | Same exception |
| Next call returns a primitive | Call | Done | Allocated TypeError |
| Reading `done` throws | Getter for `done` | Done | Same exception |
| `done` is truthy | Getter for `done` | Done | `Ok(None)` |
| Reading `value` throws | Getter for `value` | Done | Same exception |
| `done` is falsy and `value` is `v` | Getter for `value` | Unchanged | `Ok(Some(v))` |

In particular `Some(Undefined)` reaches the loop body. `None` skips
the value read. A record's `done` flag does not itself prevent a
subsequent call to `IteratorNext`. Callers decide when to stop.

## Several iterators

[`IteratorCloseAll`](https://tc39.es/ecma262/2026/#sec-iteratorcloseall)
works from the end of the input list. Each attempted close looks up
`"return"` in the state left by later entries. When present and callable,
the method receives the iterator as `this` and an empty argument list.
Each failure can change what the next lookup sees.

The [list proofs](../../examples/javascript/iterator_closing.hthr) give
three useful ways to reason about a caller.

- `close_append` decomposes closing `xs ++ ys` into closing `ys` and then
  `xs`, threading both the completion and the store.
- `drain` proves that an incoming throw survives all attempts, including
  errors in lookup or invocation. The resulting store is exactly the
  store from all those attempts. An invalid return value does not allocate
  another error on this path.
- `first_throw` lets a successful suffix change the store. If the next
  close throws, its error survives every remaining close. Repeated
  records are visited once per occurrence.

The non-throw payload is a type parameter. It may include a return
value, a break target or a continue target. The close proofs preserve
that payload on success without inspecting it. Full statement evaluation,
async iteration and iterator helpers still need their own translations.

## Observable and hidden effects

The [JavaScript fixture](../../scripts/ecma-import/iterator-cases.js)
uses an iterable whose `next` getter replaces itself with a method
that throws. Each loop reads the getter once. Even after a `continue`
the second step calls the original method. The fixture checks every
method and getter receiver, checks for zero arguments, and records
the intervening reads and loop body visits. The result includes the
identity of a thrown sentinel or the class of a native `TypeError`.

The [Heather caller](../../examples/javascript/iterator_loop.hthr)
starts with a known factory, takes at most two steps and leaves on the
last yield. It calls the imported `GetIteratorFromMethod`,
`IteratorStepValue` and `IteratorClose`. The [fixture operations](../../examples/javascript/iterator_trial.hthr)
define the getters and method bodies. The state's first yield can be
fixed to `true`, followed by the action under test. The result is
independent of the implementation of `has` or `set`. Both remain
arbitrary parameters of the proof.

| Cases | What varies | Count |
|---|---|---:|
| Opening | Factory throws or returns a primitive, next lookup throws or gives a non-callable value | 4 |
| Before entering the final body | Six ways to stop or fail, with or without a leading yield | 12 |
| Closing | Two yielded values, eight return behaviors, three exits and two loop lengths | 96 |

For example, if the final yield is `undefined`, the body returns,
and `return()` returns `undefined`, the visible outcome is a `TypeError`.
If reading the method gives `undefined`, the body's return survives.
With a throwing body the original exception survives in both cases.

[`invisible`](../../examples/javascript/iterator_hidden.hthr) shows why
trace agreement alone is insufficient. Consider two getters, one
returning `undefined` and the other returning `true`. Both getters run
once. Neither calls a method. When the body throws, the same exception
escapes and the event logs are equal. In the second case `GetMethod`
allocates a new `TypeError` before close restores the incoming exception.
The fresh identity counter in the model advances by one. By contrast,
a callable method returning `true` runs, but the incoming throw takes
precedence before the primitive result would trigger allocation.
This models the abstract allocation in ECMA-262. An engine can optimize
away an allocation that no JavaScript observer can detect.

### Reproduce the comparison

```sh
scripts/ecma-import/compare-iterators.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group iterators
```

The [predictor](../../scripts/ecma-import/iterator_probes.py) proposes
one equation per input. Heather replays the shared
[opening](../../examples/javascript/iterator_phases.hthr),
[yield](../../examples/javascript/iterator_yield.hthr) and
[closing](../../examples/javascript/iterator_end.hthr) proofs.
Any distinct engine answer requires a proof of inequality. The tests
change the number of lookups, drop a close call and substitute the
wrong exception. All three changes break the proof.

All 112 equations agreed in Node 24.22.3 and 26.15.1,
SpiderMonkey 128.14.0, QuickJS 2025-04-26 and 2026-06-04,
Chromium 156.0.8078.79 and Firefox 153.5.1. The five shells each
passed 44 runs over the 22 `iterator-*.js` and `generator-*.js` files
in [Test262's for-of directory](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/for-of).
These runs exercise the engines directly. The formal claims concern
the bounded caller and imported operations.

## Collecting a list

What happens if an iterator yields `undefined`, yields `undefined` again
and then throws `"late"`? A caller can observe both successful reads
and any writes made just before the throw. It receives `"late"` and has
no partial list to use. If the third read signals exhaustion, the caller
gets `[undefined, undefined]`. Neither value ends the loop.

```sh
scripts/ecma-import/translate.py --show IteratorToList
scripts/capped target/release/heather check examples/javascript/iterator_endless.hthr
```

The [six numbered steps](https://tc39.es/ecma262/2026/#sec-iteratortolist)
start with an empty list. The translator emits one poll for the `Repeat`
body. The poll propagates a throw, completes on `~done~` and appends
one element otherwise. Each [resumable run](../../examples/javascript/iterator_collect.hthr)
makes at most as many polls as requested. The `split` theorem permits
a pause after any number of polls. Resuming a finished run has no effects.

| Budget | Two yields followed by exhaustion | Two yields followed by a throw |
| --- | --- | --- |
| 0 | Waiting with `[]` | Waiting with `[]` |
| 1 | Waiting with `[undefined]` | Waiting with `[undefined]` |
| 2 | Waiting with `[undefined, undefined]` | Waiting with `[undefined, undefined]` |
| 3 or more | Returns both elements | Throws `"late"` |

Each row includes the store after the reads that actually ran.
[`Yields`](../../examples/javascript/iterator_prefix.hthr) records a
successful read per list element, threading the entire session between
them. [`trace_iff`](../../examples/javascript/iterator_trace.hthr)
proves that each outcome has exactly the stated form and that every
such trace gives that outcome. [`record_law`](../../examples/javascript/iterator_state.hthr)
keeps the saved method and iterator identity across the whole loop.
A pause preserves the original `[[Done]]` flag. Both exits set it.

The same poll defines an unbounded [interaction tree](../../examples/javascript/iterator_tree_laws.hthr).
Two theorems remove the budget from client proofs.

- [`produces_iff`](../../examples/javascript/iterator_program.hthr)
  characterizes returns and throws by a finite prefix followed by one
  final read. On a throw the prefix is a witness in the proof.
- [`diverges_iff`](../../examples/javascript/iterator_endless.hthr)
  characterizes divergence by successful prefixes of every length.
  To use `endless_of_invariant`, give a property of the initial session
  and show that each read yields an element and preserves the property.

Individual calls and getters here either return or throw. A getter that
itself loops forever would need a model of suspended calls as well.

## What next returns

A result object has a public shape. Even at exhaustion it has its own
`"value"` property. Try a built-in array iterator.

```js
const it = [undefined].values()
const a = it.next()
const b = it.next()
Object.keys(a)                // ["value", "done"]
Object.hasOwn(b, "value")     // true
Array.of(a.done, b.done, a === b)  // [false, true, false]
```

[`CreateIteratorResultObject`](https://tc39.es/ecma262/2026/#sec-createiterresultobject)
allocates an ordinary object with `%Object.prototype%`. It writes
`"value"` first, then `"done"`. The [generated operation](../../examples/javascript/iterators.hthr)
accepts an allocator and ordinary methods. The proof instantiates them
with the existing [dictionary heap](../../examples/javascript/dictionary_publish.hthr).

- [`result_built`](../../examples/javascript/iterator_result.hthr)
  uses the heap's `Space` invariant. Both writes succeed and the next
  free identity advances once. Earlier objects keep their cells, key
  history, extensibility, prototype paths and recorded internal slots.
- [`cells` and `keys`](../../examples/javascript/iterator_properties.hthr)
  prove that both own properties are writable, enumerable and configurable.
  Their first letters disqualify them as decimal indices. Ordinary own
  key enumeration therefore returns them in creation order.
- [`readable` and `read_result`](../../examples/javascript/iterator_read.hthr)
  connect the result to the next step. Both lookups resolve to own data
  properties without invoking a getter. When the flag is true,
  `IteratorStepValue` stops after reading `"done"`.

The allocation proof records the prototype slot. The reads concern own
properties and work with any inherited methods. The array iterator in
the console example is one way to observe the result format.

## From a list and back

How many times must you call `next` to collect `[undefined, 7, 7]`?
After three calls the collector has all three values. It still needs
a fourth call to discover that the iterator is done. The first and
last result objects both contain `undefined`. Only the last is done.

The specification uses a private [list iterator](https://tc39.es/ecma262/2026/#sec-createlistiteratorRecord).
It holds the intrinsic next method directly in an Iterator Record.
There is no lookup of a `"next"` property on the new object. The
[generated definitions](../../examples/javascript/generators.hthr)
tie the captured list to a closure, create its generator and build
the record. [`opened`](../../examples/javascript/generator_list.hthr)
describes the resulting heap and record.

For **any finite list of ECMAScript values**, start in a heap with
space for fresh objects and no generator entries at or above the
next free identity. [`empty_ready`](../../examples/javascript/generator_cell.hthr)
constructs such a heap. Write `m` for the list length and `n` for
the number of available polls.

| Polls | What the collector returns | Fresh objects so far |
| --- | --- | --- |
| `n ≤ m` | The first `n` items and a session pointing at the remaining suffix | `1 + n` |
| `n > m` | Success with the original list, in order | `2 + m` |

[`paused_at`](../../examples/javascript/generator_pause.hthr) proves
the first row, including the empty prefix. [`round_trip`](../../examples/javascript/generator_round_trip.hthr)
proves the second. The same trace proves `unbounded` for the interaction
tree without a poll limit. No hypothesis about calls to unrelated objects
is needed. Each step [dispatches](../../examples/javascript/generator_dispatch.hthr)
to the saved intrinsic, [publishes](../../examples/javascript/generator_publish.hthr)
a real result object and [reads it](../../examples/javascript/generator_step.hthr)
through `IteratorStepValue`.

Where did the allocations go? The generator takes the first identity.
[`all_results`](../../examples/javascript/generator_results.hthr) locates
all `m + 1` results consecutively in the **final** heap, including the
last one. Every result retains its prototype slot, key order, item and
flag. [`effects` and `again`](../../examples/javascript/generator_effects.hthr)
show that the generator is completed, other generator entries are
unchanged and the caller is running again. Calling `next` once more
allocates another fresh object with `value: undefined` and `done: true`.

Run the reader and check the combined proofs from the repository root.

```sh
scripts/ecma-import/translate.py --show CreateListIteratorRecord
scripts/ecma-import/translate.py --show CreateIteratorFromClosure
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_results.hthr
```

The [source reader](../../scripts/ecma-import/generator_model.py)
binds the loop variable, capture and closure explicitly. Changing either
Boolean changes the generated program. An [independent reader](../../scripts/ecma-import/generator_tree.py)
checks the ESMeta trees, including the direction of the loop and the
restore target. Tests also compile intentionally wrong programs and
check that the proofs reject them.

### Scope of the generator model

The [synchronous interpreter](../../examples/javascript/generator_execute.hthr)
runs a zero-argument closure whose next instruction yields a value,
finishes or throws. The stack and typed generator slots share the
[store](../../examples/javascript/generator_inputs.hthr) with ordinary
objects. Allocation records the slot names. A separate map at the same
identity holds the live phase, context, brand and continuation.
The client provides the intrinsic identities and the behavior of other
calls. This proof concerns the private list closure. General generator
function bodies, `yield*`, asynchronous generators and public array
iterators need further semantics.

## When next can run

Can a generator call its own `next` while it is running? Try this in
a JavaScript console.

```js
function* once() {
  try { it.next() }
  catch (err) { yield err.name }
  return 42
}
const it = once()
it.next()  // { value: "TypeError", done: false }
it.next()  // { value: 42, done: true }
```

The first call enters the body. The nested call encounters a generator
whose state is `executing`. The body catches its own failed attempt and
continues. The formal result below concerns the nested call. The example
also uses JavaScript function syntax and a catch handler.

[`accepted_iff`](../../examples/javascript/generator_accepted.hthr)
characterizes **every successful validation**. The receiver must be
the object identified by the result, both slot tests must succeed,
the stored brand must equal the supplied brand, and the generator
must be suspended or completed. Success leaves the entire store
unchanged. The type of the retained slots supplies the context required
by the assertion. The empty brand differs from every string, including
the empty string.

- [`inspect_slot`](../../examples/javascript/generator_fields.hthr)
  recovers `RequireInternalSlot` when the caller ignores the value
  read from the second slot. The two checks work on independent inputs,
  even for a receiver with a state slot and no brand slot.
- [`verdict`](../../examples/javascript/generator_verdict.hthr) separates
  a primitive receiver, a missing state, a missing brand, a wrong brand
  and a running generator. Each rejection runs exactly the supplied
  `TypeError` allocation, including its effects.
- [`Client::no_reentry`](../../examples/javascript/generator_busy.hthr)
  applies to the heap after entering a generator. For any brand and
  argument list, even through `Call`, a nested `next` fails. A nonempty
  brand fails before the state test. A matching empty brand reaches it.
  [`Client::allowed`](../../examples/javascript/generator_dispatch.hthr)
  links validation to the existing round trip.
- `GetGeneratorKind` distinguishes a missing Generator component from
  a synchronous or asynchronous generator using the running context
  and the async slot test. The three [kind laws](../../examples/javascript/generator_busy.hthr)
  check each case. Running asynchronous bodies remains separate work.

## When return yields again

What should `it.return(7)` do if the generator has a `finally` block
that itself yields? A caller has to be prepared for `done: false`.

```js
function* job() {
  try { yield "work"; return 42 }
  finally { yield "cleanup" }
}
const it = job()
it.next(88)   // { value: "work", done: false }
it.return(7)  // { value: "cleanup", done: false }
it.next(99)   // { value: 7, done: true }
```

Run that sequence again, replacing the last call with `it.throw(9)`.
The exception `9` replaces the pending return. In the other direction,
`it.throw(7)` as the second call and `it.return(9)` as the third call
give a successful result containing `9`. These are all nine choices of
method for the last two calls. Each entry describes the third outcome.

| Second call | Third call `next(x)` | Third call `return(y)` | Third call `throw(z)` |
| --- | --- | --- | --- |
| `next(a)` | Return 42 | Return y | Throw z |
| `return(b)` | Return b | Return y | Throw z |
| `throw(c)` | Throw c | Return y | Throw z |

### Reading the proof

1. [`Client::received`](../../examples/javascript/generator_command.hthr)
   runs any of the three [translated methods](../../examples/javascript/generator_methods.hthr)
   on an unbranded generator. The entry point passes a normal, return
   or throw completion. Return and throw records carry a value and
   have a fixed empty target. An internal normal message can carry
   `~empty~`. The built-in `next()` passes `undefined`.
2. [`starting` and `at_yield`](../../examples/javascript/generator_drive.hthr)
   separate the first call, which discards the incoming value, from
   later calls, which pass a message to the saved continuation.
   [`before_start`](../../examples/javascript/generator_cancel.hthr)
   proves that an initial `return` or `throw` completes the generator
   without starting the body. Neither yield runs in that case.
3. The [example body](../../examples/javascript/generator_cleanup.hthr)
   uses a continuation to remember the pending exit across the cleanup
   yield. The three values are arbitrary. [`Cleanup::exact`](../../examples/javascript/generator_sequence.hthr)
   composes creation and three invocations in the actual store. The
   caller catches the third exception, if any.
4. [`Cleanup::outcome`](../../examples/javascript/generator_outcome.hthr)
   locates the two earlier results in the final heap. Each keeps
   its prototype, ordered pair of keys, exact item and false flag,
   even when the third call throws. A final return creates one more
   result with the true flag. Including the generator, the run
   allocates four objects on return and three on throw.
5. After completion, [`permanent`](../../examples/javascript/generator_series.hthr)
   covers any finite list of subsequent commands. The caller catches
   throws and keeps going. Each `next` returns `undefined`, each
   `return` returns the supplied value and each `throw` throws the
   supplied exception. All successful calls create distinct done
   results. Every earlier object is preserved, and the context stack
   and generator entries stay unchanged.

```sh
scripts/ecma-import/translate.py --show GeneratorResumeAbrupt
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_outcome.hthr
```

The [source reader](../../scripts/ecma-import/generator_resume.py)
distinguishes the resume result in step 12 of `GeneratorResumeAbrupt`
from the incoming parameter in step 3.2. The [ESMeta reader](../../scripts/ecma-import/generator_resume_tree.py)
checks the saved context, the message, the nested steps and the exact
assertion about the caller. The draft puts the context switch in
`RunSuspendedContext`. Before comparing the two editions the importer
checks the whole helper, including the return of the resumed completion.

The methods here are the built-in bodies after argument binding.
Arbitrary method lookup, generator function declaration and execution
of source text are outside the table. The example supplies its two yields
and fallback value. The [proof from statements](#compiling-a-yielding-finally)
relates the generated `try` rule to this machine. The proofs of message
delivery and permanent completion work for any body in this synchronous
instruction language.

## Comparing generator results

```sh
scripts/ecma-import/compare-generators.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group generators
```

The [JavaScript fixture](../../scripts/ecma-import/generator-cases.js)
uses a distinct symbol for each yielded value, the fallback, each
argument and an extra argument. Every call under test has one of four
argument lists. It may receive no argument, explicit `undefined`, a
symbol, or a symbol followed by the extra argument.

- In 144 cases `next` starts the body before the two calls under test.
  Each of those calls has three possible methods and four argument lists.
  The first two calls of the whole sequence each yield a value.
- In 96 cases the first call is `return` or `throw` before the body starts.
  The caller catches any exception and calls another method. The
  [initial exit proof](../../examples/javascript/generator_immediate.hthr)
  uses the same generator for both calls.

After the calls, the fixture inspects every saved result. Reusing the
generator or an earlier object fails the identity check. The
[Heather observer](../../examples/javascript/generator_inspect.hthr)
checks the exact expected identity, prototype, creation order, property
attributes, value and flag in the final heap. [`Cleanup::samples`](../../examples/javascript/generator_trace.hthr)
proves what the observer sees for any ready initial heap. For the
144 runs that enter the body, the certificate uses
[`Cleanup::from_source`](../../examples/javascript/generator_evidence.hthr)
to compute the expected answer from the translated statement. The
[predictor](../../scripts/ecma-import/generator_probes.py) supplies
candidates for these equations. Tests also require proofs of inequality
for a repeated value, the wrong done flag and three other false results.

All 240 observations agreed in Node 24.22.3 and 26.15.1,
SpiderMonkey 128.14.0, QuickJS 2025-04-26 and 2026-06-04,
Chromium 156.0.8078.79 and Firefox 153.5.1. The five shells also ran
the [61 Test262 scripts](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/GeneratorPrototype)
in both ordinary and strict mode. All 610 runs passed. Some scripts
exercise other language features, including nested `catch` blocks.
They check the engines directly.

## The empty message

A normal completion need not contain a JavaScript value. In particular
`~empty~` differs from `undefined`. This matters at the boundary between
three published algorithms.

1. [`%StringIteratorPrototype%.next`](https://tc39.es/ecma262/2026/#sec-%25stringiteratorprototype%25.next)
   sends `~empty~` with the string iterator brand. The Map and Set
   methods do the same with their respective brands. The ordinary
   `%GeneratorPrototype%.next` sends its argument, which defaults
   to `undefined`.
2. [`GeneratorResume`](https://tc39.es/ecma262/2026/#sec-generatorresume)
   accepts a language value or `~empty~`. It wraps that input with
   `NormalCompletion` and passes the record to the suspended context.
3. [`GeneratorYield`](https://tc39.es/ecma262/2026/#sec-generatoryield)
   returns exactly that record when resumed. Its heading permits
   a normal result containing a language value or an abrupt completion.
   A normal record containing `~empty~` fits neither alternative.

The [translation](../../examples/javascript/generator_yield.hthr)
saves a continuation when it returns the iterator result to the caller.
Only a later resumption supplies the record that will reach the body.
[`outside_signature`](../../examples/javascript/generator_message.hthr)
exhibits the precise message on this path.
[`reached` and `on_second_call`](../../examples/javascript/generator_reached.hthr)
begin with an arbitrary ready heap. Create a branded iterator from any
closure whose first instruction yields. The first call returns a fresh
result object and the second passes `Ok(None)` to the waiting yield.
The [empty heap](../../examples/javascript/generator_cell.hthr) and
[nonempty list closure](../../examples/javascript/generator_list.hthr)
supply concrete inputs. This construction uses `CreateIteratorFromClosure`
directly, with an explicit brand.

The original text is preserved. The [contract reader](../../scripts/ecma-import/contracts.py)
records the published normal result `Value` and checks callers against
`Value|Empty`. It stops for review if the signature changes. This is a
local widening of the result type, separate from the two numbered-step
corrections. Changing the message to `undefined` instead would preserve
the final outcome and store for a continuation that discards the normal
value, by [`discarded`](../../examples/javascript/generator_reached.hthr).
That explains why an engine test of the resulting iteration can miss
this discrepancy.

The three `next` clauses also suppress the user-code effect.
[`Client::quiet`](../../examples/javascript/generator_quiet.hthr)
lets us replace all external hooks except the error allocator, for
any receiver in a heap with fresh space. It covers the synchronous
instruction language in this model. A richer instruction language
with arbitrary calls would need stronger invariants on branded bodies.

```sh
scripts/ecma-import/translate.py --uses GeneratorYield
scripts/ecma-import/translate.py --uses GeneratorResume
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_reached.hthr
```

## Iterating a string

One `next()` call can consume two code units. A lone surrogate
survives the same operation unchanged.

```js
const s = "\uD83D\uDE80\uD800a"
const it = s[Symbol.iterator]()
const a = it.next()
const b = it.next()
const c = it.next()
const end = it.next()
console.log([a.value, b.value, c.value, end.done])  // ["🚀", "\uD800", "a", true]
```

The [reader](../../scripts/ecma-import/string_iteration.py) follows
the seven calls in the source. The [generated body](../../examples/javascript/string_iterator.hthr)
saves the converted string and starts at offset zero. Its loop test
supplies the bound required by `CodePointAt`. After reading the half-open
substring it saves the *next* offset in a continuation. Recomputing the
length from the same immutable string gives the original length on
every resume.

For an object receiver, conversion itself can run user code.
[`capture_once`](../../examples/javascript/string_capture.hthr) compares
two complete executions for any number of calls. After a successful
conversion, using the original receiver is equivalent to starting with
the resulting primitive string in the **post-conversion heap**. This
includes changes to the next allocation index. `capture_failure`
preserves the exception and the heap from a failed conversion.
`no_string` checks the three direct TypeError cases.

### From the first call to the final heap

1. [`UTF16::slice`](../../examples/javascript/string_piece.hthr) uses
   the stride from [indexed reads](javascript-indices.md) and the
   code point round trip. The prefix of the remaining code units is
   exactly the encoding of the current code point.
2. [`remaining`](../../examples/javascript/string_yields.hthr) inducts
   over the code points. It relates each saved position to the
   corresponding suffix of the original string. The proof includes
   the transition from suspended yield back into the loop.
3. [`Client::deliver`](../../examples/javascript/generator_delivered.hthr)
   works for any modeled branded iterator offering a finite sequence.
   It calls the actual `next` method, allocates a different ordinary
   object at every step, restores the caller and leaves earlier objects
   intact. [`readback`](../../examples/javascript/generator_readback.hthr)
   inspects the returned identities after **all** calls, including
   the final one. It checks the prototype, key order, both data
   properties and their attributes.
4. [`Client::string_trace`](../../examples/javascript/string_trace.hthr)
   gives one string per code point followed by a fresh object with
   `value` set to `undefined` and `done` set to `true`.
   [`string_effects`](../../examples/javascript/string_effects.hthr)
   counts exactly two allocations beyond the number of code points,
   including the iterator. Another call still allocates a fresh done
   object.
5. [`Client::string_round_trip`](../../examples/javascript/string_round_trip.hthr)
   reconstructs every original code unit from this trace. Its decoder
   rejects malformed results, a throw and a missing or misplaced end.

These laws assume a heap with a free tail, the intrinsic methods, and
no interference between calls. They cover arbitrary JavaScript strings.
They make no claim about splitting text into grapheme clusters.

[`Client::second_string`](../../examples/javascript/string_message.hthr)
gives a concrete route to [the empty message](#the-empty-message)
for every nonempty string. Call the iterator method above
and resume its result twice. The first call suspends the closure.
The second supplies `Ok(None)` to the yield. Sending
`Ok(Some(Undefined))` in its place would leave both the returned
value and the entire heap unchanged.

### Comparing the editions

In ES2025, `RequireObjectCoercible` returns the input and the closure
ends with `undefined`. ES2026 checks the receiver and keeps the original
input for `ToString`. The closure ends with `~unused~`. Retaining both
end values lets the review locate the point where their distinction
disappears. Normal generator completion creates the same done result
for either. The [review](../../scripts/ecma-import/string_iteration.py)
proves the coercion comparison for every receiver and a step comparison
at every offset with the same activation. On a primitive string it also
proves equality of the two traces all the way through completion.
The heaps can contain different stored code. The draft reuses the
receiver variable for the converted string and agrees directly.

### Checking the objects in engines

```sh
scripts/ecma-import/translate.py --show 'String.prototype[Symbol.iterator]'
scripts/capped target/release/heather check --root examples/javascript examples/javascript/string_effects.hthr
scripts/ecma-import/compare-string-iterators.py --engine node --test262 target/ecma/test262 --replay
```

The [fixture](../../scripts/ecma-import/stringiter-cases.js) holds on
to every result. It uses `charCodeAt` to read the chunks independently
of the iterator. The [certificates](../../examples/javascript/string_certificates.hthr)
check the proposed grouping, the number of calls and the results of
the actual model. The 114 inputs cover every sequence of up to three
units from a four-element alphabet, boundary values and longer strings.
All 798 observations agreed in the same seven engines as the
[generator comparison](#comparing-generator-results). The five shells
passed 380 Test262 runs, 110 of them for `String.prototype[Symbol.iterator]`
and `%StringIteratorPrototype%.next`. The rest check `codePointAt` and
`fromCodePoint`.

## What escapes a generator body?

Run these three functions and inspect the first result of each.

```js
function* fall() { 41 }
function* done() { return undefined }
function* fail() { throw undefined }
fall().next()   // {value: undefined, done: true}
done().next()   // {value: undefined, done: true}
fail().next()   // throws undefined
```

An expression statement can leave a value in a normal completion.
[`GeneratorStart`](https://tc39.es/ecma262/2026/#sec-generatorstart)
discards that value. An explicit return keeps its own value. A throw
escapes without allocating an iterator result. These are the three
exits in the [translated closure](../../examples/javascript/generator_start.hthr).

```sh
scripts/ecma-import/translate.py --show GeneratorStart
scripts/ecma-import/translate.py --uses Evaluation
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_exit_equality.hthr
```

### Installing code

Before a generator has a saved context, `Initial` carries a proof of
`~suspended-start~`. Installation associates that context with the
generator and saves its code. The call itself returns `~unused~`.
The [installation laws](../../examples/javascript/generator_install.hthr)
show that the first request starts at the captured state, independent
of the value sent by `next`. For a function body the input carries the
parse node's identity and scope tree, along with a translation to
instructions. `specialize` proves that installing this pair is
equivalent to installing the translated program as a nullary closure.
The instructions here cover yield and termination. Translating an
arbitrary function body is still open.

The importer tracks both assignments to `_result_`. Step 4.3.1
saves the completion of `Evaluation` on a `FunctionBody`. Step 4.4.2
saves the completion from invoking the closure. A `?` in either
assignment would propagate an exception too early, before restoring
the caller. The `?` on the saved result comes after both restoration
and the transition to `~completed~`.

### Distinguishing two exits

Fix a [ready heap](../../examples/javascript/generator_epilogue.hthr)
and the same activation at an already allocated identity. For any two
body completions `r` and `t`, [`Client::same_end_iff`](../../examples/javascript/generator_exit_equality.hthr)
proves that running the last instruction gives equal answers **and**
equal final heaps exactly when `public_exit(r) = public_exit(t)`.
The projection sends every normal result to `Returned(Undefined)`
and preserves each explicit return and throw. This compares two runs
from the same store. Two separate calls still allocate distinct objects.

One direction reads the returned object's actual properties and
distinguishes them from an exception. The other factors the execution
through the projected exit. `Client::finalized` also gives the caller
stack, completed state, allocation count and preservation of the other
generators and existing ordinary objects. These laws apply once the body
has reached its last instruction. They make no termination assumption
about how it gets there.

The [edition reader](../../scripts/ecma-import/generator_start.py)
checks ES2025's implicit normal wrapping and the draft's explicit
resumption of the caller. In the draft the throw case comes first.
Heather compares the installed program, each exit and the full transfer
including the store. The [independent tree](../../scripts/ecma-import/generator_tree.py)
checks the same context removal, branch tests and result flag against
ESMeta. Changing the flag to `false` in just one reader breaks agreement.

## When does a generator call throw?

```js
const changed = Object.create(null)
function* g(x = (g.prototype = changed, 41)) { throw x }
const methods = Object.getPrototypeOf(g.prototype)
const it = g()
Object.getPrototypeOf(it) === changed  // true
methods.next.call(it, 9)              // throws 41
```

The initializer has already run by the time `g()` returns. The body
starts only when the intrinsic `next` method runs. Using the saved
method matters here because `changed` does not inherit `next`.
If the initializer itself throws, `g()` throws immediately.

```sh
scripts/ecma-import/translate.py --show EvaluateGeneratorBody
scripts/ecma-import/translate.py --uses FunctionDeclarationInstantiation
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_errors.hthr
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_observe.hthr
```

[`EvaluateGeneratorBody`](../../examples/javascript/generator_body.hthr)
is the runtime rule for `GeneratorBody : FunctionBody`. The [reader](../../scripts/ecma-import/generator_body.py)
checks the grammar, both parameters, all three internal slots and the
order in which the fresh object is initialized. It passes the child
function body to `GeneratorStart` and returns a *return completion*
containing the new generator. The incoming function context is the one
saved by `GeneratorStart`. A built-in iterator instead creates a new
context with a null function.

[`Entry::throws_iff`](../../examples/javascript/generator_errors.hthr)
covers every argument list and store. A throw with value `x` and final
store `u` has precisely two possible sources.

1. Declaration instantiation throws `x` and leaves `u`.
2. Instantiation succeeds. Looking up the prototype **in that resulting
   store** throws `x` and leaves `u`.

For the [successful path](../../examples/javascript/generator_entry.hthr),
the allocation index is the one *after* the prototype lookup. The
[prototype proofs](../../examples/javascript/generator_parent.hthr)
read the returned object's `[[Prototype]]`. If the public property held
an object, the new generator points to it. On a primitive, the default is
`%GeneratorPrototype%` of the function's resolved realm. Resolution itself
uses the state after the property read.

The [handoff laws](../../examples/javascript/generator_handoff.hthr)
start with a caller frame. `first_next` runs the saved first instruction,
ignoring the sent value. `skip_body` checks an initial `return` or `throw`
and one subsequent command against the same final heap. For a first
instruction that ends the body, [`watch_end`](../../examples/javascript/generator_observe.hthr)
also gives the prototype and both method outcomes.

The [inputs](../../examples/javascript/generator_call.hthr) make the
boundary explicit. The rule takes the effect of
`FunctionDeclarationInstantiation`, including the evaluation of
parameter defaults, and a translation of the function body that can
capture the resulting environment. Its theorems quantify over both.
They leave the translation of declaration instantiation and the outer
`[[Call]]` steps open. The model uses an ordinary property store and the
same [constructor rule](../../examples/javascript/creation.hthr) as
the Number, Boolean and SharedArrayBuffer models.

## Which prototype does the first call get?

A default parameter can change the prototype of the generator that is
about to be created. This test needs no special inspection API.

```js
const fresh = {}
function* g(x = (g.prototype = fresh)) { return x }
const old = g.prototype
const it = g()
const parent = Object.getPrototypeOf(it)
const result = [g.prototype === fresh, parent === fresh, parent === old,
  Object.getPrototypeOf(g(0)) === fresh]
result
```

The specification gives `[true, true, false, true]`. Node 24.22.3 gave
`[true, false, true, true]`. The assignment happened and the second
call saw the new prototype. Only the first generator inherited from the
old one. Node 26.15.1 produced the specified result.

[`Scene::order_matters_iff`](../../examples/javascript/generator_order.hthr)
compares two executions of `EvaluateGeneratorBody`. One reads the prototype
after declaration instantiation. The other saves the value of this one
own data property before instantiation and uses it at lookup. Their
observations differ **exactly when all three conditions hold**.

1. The first argument is missing or `undefined`.
2. The initializer finishes normally.
3. Its write replaces the original prototype with a different value.

The theorem quantifies over argument lists and replacement values in
this heap model. The function, its original prototype, a fresh replacement
and the intrinsic prototype have separate identities. Both commands and
each of the three body endings below can be chosen freely.
A primitive replacement selects the intrinsic prototype. If the default
throws after the write, the caller sees the changed property and the
exception in either order. There is no generator to inspect in that case.

The [example](../../examples/javascript/generator_scene.hthr) supplies
a one-parameter initializer and the bodies `x;`, `return x;` and `throw x;`.
The [assignment proof](../../examples/javascript/key_write_data.hthr)
uses ordinary `[[Set]]` on a writable data property and preserves its
attributes and key order. [Binding the parameter](../../examples/javascript/generator_parameter.hthr)
records the value in the environment or propagates the exception.
[`Scene::answers`](../../examples/javascript/generator_timing.hthr)
then reads the descriptor of `g.prototype` at the end of the call.
On success it also reads the new object's prototype, invokes two saved
intrinsic methods and inspects both retained results in the final store.
The argument selection and these three bodies are hand-written clients
of the translated rules. General parameter binding and statement
evaluation remain separate work.

```sh
scripts/ecma-import/compare-generator-entry.py --engine node --replay
```

The [fixture](../../scripts/ecma-import/generator-cases.js) varies four
defaults (object, `null`, symbol, write then throw), four argument lists
(missing, explicit `undefined`, supplied, extra), the three bodies and
both calls to `next`, `return` or `throw`. That gives 432 cases per engine.

| Engine | Specified observations | Different observations explained by an early read |
| --- | ---: | ---: |
| Node 24.22.3 | 270 | 162 |
| Node 26.15.1 | 432 | 0 |
| Chromium 156.0.8078.79 | 432 | 0 |
| Firefox 153.5.1 | 432 | 0 |
| SpiderMonkey 128.14.0 | 432 | 0 |
| QuickJS 2025-04-26 | 432 | 0 |
| QuickJS 2026-06-04 | 432 | 0 |

The [comparison](../../scripts/ecma-import/generator_entry_probes.py)
proves the prediction for every input. For each distinct disagreement it
proves the inequality too. When the early read predicts that answer,
Heather also checks the positive equation for the changed execution.
This explains all 162 differences, without assuming how any engine is
implemented. The command reports disagreements and exits unsuccessfully
on Node 24.22.3.

Add `--test262 path/to/test262` for 20 pinned scripts in both modes.
Node 24.22.3 failed both runs of
[`generator-created-after-decl-inst.js`](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/generators/generator-created-after-decl-inst.js),
which uses `null` and checks the first generator. It passed the other
38 runs. The other four shells passed all 40 runs each.

## What survives finally?

```js
function run(trace) {
  try { throw 1 }
  catch (x) { return x + 1 }
  finally { trace.push(3) }
}
const trace = []
const result = run(trace)  // 2
trace                      // [3]
```

A normal cleanup keeps the pending return and leaves its own changes
to the store. Replacing `trace.push(3)` by `return 3` changes the
function result to 3. A `throw` in the cleanup likewise takes priority.
The `catch` applies to exceptions from the protected block alone.

The [statement reader](../../scripts/ecma-import/statement_model.py)
translates every alternative of [`TryStatement`](https://tc39.es/ecma262/#sec-try-statement-runtime-semantics-evaluation).
It follows the binding of the pending completion through the throwing
branch, the join with the other branch and the possible replacement by
a cleanup. The [call index](../../scripts/ecma-import/source_map.py)
checks the `[[Value]]` read as an argument to `CatchClauseEvaluation`.
Its receiver is the exception's completion record at that step.
The [tree reader](../../scripts/ecma-import/statement_tree.py)
resolves ESMeta's numeric alternative against the grammar, then checks the
child calls, their markers, the conditional assignments and the final
`UpdateEmpty` on each path.

[`Record<A>`](../../examples/javascript/statement_inputs.hthr) keeps the
target label independently of the kind and payload. Empty and present
values are possible for a normal completion, a break or a continue.
Returns and throws always carry a value. In particular `Some(Undefined)`
is distinct from `None`. [`Record::transfer`](../../examples/javascript/statement_payload.hthr)
shows how `UpdateEmpty` chooses the first present value, preserving the
kind and target. `Record::combine` shows why filling twice with
`undefined` has the same effect as filling once.

### When is nesting equivalent?

The [generated rules](../../examples/javascript/statements.hthr) accept
a continuation. Each child supplies a whole completion and its resulting
state when it finishes. A yield can save that continuation for later.
[`combined_result`](../../examples/javascript/statement_finally.hthr)
gives the full answer for ordinary state transitions. It includes
labelled transfers from any of the three children.

```js
try { B() } catch (e) { C(e) } finally { F() }
try { try { B() } catch (e) { C(e) } } finally { F() }
```

[`same_result`](../../examples/javascript/statement_nested.hthr)
proves the equivalence at the level of the three child computations.
Nesting runs `UpdateEmpty` once more before starting the cleanup.
The cleanup sees the same state and cannot read the pending completion.
If it completes normally, `Record::combine` removes the extra fill.
If it completes abruptly, its own completion replaces both alternatives.

`nested` states the more general version for a chosen relation on
observations. Each action must preserve that relation when given two
continuations that agree pointwise. `run_respects` proves the condition
for **every** ordinary state transition. `catch_respects` and
`finally_respects` let us compose such actions. This proof requires
no axiom of function extensionality.

These laws assume the same block, handler and cleanup computations in
both programs. The importer checks the interface of `CatchClauseEvaluation`.
Construction of the catch environment, binding the parameter and restoring
the outer environment are still supplied by that child computation.

## Compiling a yielding finally

Take `try { yield work; return fallback } finally { yield cleanup }`.
If the caller sends `return(7)` and then `throw(8)`, the second yield
must still happen. Its resumption replaces the pending return, so the
third call throws `8`. Stopping at the first return and returning `7`
after the second yield are both wrong.

[`Statement::Trace`](../../examples/javascript/statement_trace.hthr)
represents a finite computation. A leaf contains a completion and state.
A suspension contains a value, state and continuation for every possible
reply. `observe` supplies a finite list of replies. It records each yield
and either the waiting suspension or the final completion. The
[generator specialization](../../examples/javascript/generator_syntax.hthr)
has no local writes. It uses the real resume messages, including normal
`~empty~`, `undefined`, returns and throws.

The [compiler](../../examples/javascript/generator_machine.hthr) stores
the remaining tree as its program counter. `Closed` requires that every
reachable leaf have an unlabelled normal, return or throw completion.
[`function_exit_iff`](../../examples/javascript/generator_compile.hthr)
gives the exact conversion in both directions. This excludes stray jumps
and the built-in `~unused~` result. `possible_iff` proves that a tree
has a correct implementation exactly when it is closed. The forward
argument, `necessary`, works for **any** program counter type.

[`observations_iff`](../../examples/javascript/generator_history.hthr)
characterizes implementation by agreement for every finite list of replies.
The proof in the reverse direction recovers the continuation from the first
instruction, then checks it by prepending each possible reply. `previous`
shows that appending messages cannot change an earlier yield, even for
instructions outside the compiler's image. `nesting` applies the nesting
law to two machines with different program counters. The child actions
must respect the observation relation. `emit_respects` proves the
suspension case.

[`Cleanup::same_history`](../../examples/javascript/generator_try.hthr)
relates the hand-written program counter, which holds just a pending
exit, to the compiler. [`Cleanup::agreement`](../../examples/javascript/generator_agreement.hthr)
exhibits one exit shared by the statement, compiled instructions and the
three-call heap proof. [`from_compiler`](../../examples/javascript/generator_evidence.hthr)
projects the result objects and caught exception from the final heap.

```sh
scripts/capped target/release/heather check --root examples/javascript examples/javascript/generator_evidence.hthr
python3 scripts/ecma-import/test.py Check.test_compiling_suspensions_preserves_exit_and_every_resume
```

The compiler takes finite suspension trees. The example constructs the
two yields and return from supplied values. The [list rule](#why-does-an-empty-block-keep-a-value)
sequences the first yield and return. Parsing source text and evaluating
the three expressions remain separate tasks.

## Why does an empty block keep a value?

```js
eval("1;;;;")       // 1
eval("1;{}")        // 1
eval("null;{}")     // null
eval("null;void 0") // undefined
```

The last two snippets differ by a single completion. Evaluating `{}`
produces a normal completion with `~empty~`. Evaluating `void 0`
produces a normal completion with a **present** value, `undefined`.
The [generated StatementList rule](../../examples/javascript/statements.hthr)
propagates an abrupt prefix immediately. For a normal prefix, it captures
the next item and calls `UpdateEmpty` with the prefix's payload. This
also works for labelled jumps.

[`tail_value`](../../examples/javascript/statement_empty.hthr) proves
that any number of trailing semicolons keeps the preceding payload.
`undefined_is_present` distinguishes the last two cases above, given
the expression results. These are laws of statement evaluation. The
model here starts after parsing and excludes the outer `eval` call.

[`stop`](../../examples/javascript/statement_sequence.hthr) permits
an arbitrary later computation. Even a computation that could suspend
never starts after a transfer. `labelled` follows `break` through the
fill, including its original label and the second child's final state.
`associative` permits regrouping three computations that respect the
chosen observation relation. When two consecutive items are empty,
`Record::combine` ensures they carry the same earlier value under both
groupings. `group_steps` gives equality for arbitrary ordinary state
transitions.

The two source bodies for `{}` and `;` consist of the identical step
`Return ~empty~.` The [ESMeta reader](../../scripts/ecma-import/statement_tree.py)
checks the grammar's left-hand side, alternative and optional statement
list before selecting a body. Zero means absent and one means present
for a single optional nonterminal. A second optional symbol needs an
explicit rule for the ordering of those bits.
