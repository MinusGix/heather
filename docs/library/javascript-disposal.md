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
| Node 24.22.3 and 26.15.1, Chromium 156.0.8078.79 | `get, body, async, async, sync, twice` |
| QuickJS 2026-06-04 and Firefox 153.5.1 | `get, body, async, sync, original` |

Removing either `using a` or `await using c` makes the two Node versions
call the throwing method once. Replacing `null` with `undefined` keeps
the discrepancy. The same getter runs only once in every case.

## Checking whole traces

The [comparison](../../scripts/ecma-import/compare-disposal.py) tracks
each property read, the receiver and argument count of each call, whether
the body ran, and the final completion. A distinct symbol identifies each
throw. On a chain of `SuppressedError` instances we also check the
prototype and the flags on `error` and `suppressed`.

```sh
scripts/ecma-import/compare-disposal.py --engine node --engine "$QJS" --replay
```

For browsers, install `puppeteer-core` under `target/ecma/browser` and
add `--chromium "$CHROME" --firefox "$FIREFOX"`. Each browser trial runs
in its own frame. The command exits nonzero on a disagreement. It writes
the checked equations and inequalities to `target/ecma/disposal_checked.hthr`.

| Engine | Matching traces | At least one wrapper with an own `message`, among traces with wrappers |
| --- | ---: | ---: |
| Firefox 153.5.1 | 315/315 | 151/151 |
| Node 24.22.3 | 303/315 | 155/155 |
| Node 26.15.1 | 303/315 | 155/155 |
| Chromium 156.0.8078.79 | 303/315 | 155/155 |
| QuickJS 2026-06-04 | 213/315 | 0/151 |

The last column is a separate diagnostic. The comparison leaves the
presence and text of `message` open. It includes the following inputs.

* 270 combinations of three first declarations, five middle behaviours,
  six possible tails and three body exits (fall through, return or throw).
* 18 failures during registration. The tail and body would both throw
  if reached. Earlier registrations still have to run.
* 27 controls that omit the middle declaration, with either no tail,
  `await using c = null` or `await using c = undefined`.

All 12 differences per V8 build have the form at the top of this page.
The first disposer may itself throw, and the body may exit in any of
the three ways. The duplicate call also duplicates the error in the
final chain. Returning a rejected promise in place of the immediate
throw eliminates the duplicate.

### Can another declaration make a synchronous result observable?

Every QuickJS difference was an extra read of `then` on the object
returned by the first synchronous disposer. In the trials the getter
logs the read and returns `undefined`. This smaller example also records
whether the engine calls a function returned by the getter.

```js
async function thenable() {
  const events = []
  using x = {
    [Symbol.dispose]() {
      events.push("dispose")
      return {
        get then() {
          events.push("get")
          return resolve => { events.push("then"); resolve() }
        }
      }
    }
  }
  await using y = null
  events.push("body")
  return events
}
thenable().then(console.log)
```

QuickJS reports `body, dispose, get, then` with the null declaration
before or after `using x`. Putting the null declaration in its own
nested block, removing it or replacing it with `await 0` gives
`body, dispose`. Both Node versions give `body, dispose` throughout.

[`ignore_sync`](../../examples/javascript/disposal_ignore.hthr) proves
that for **any** stack and incoming completion we can replace successful
synchronous results arbitrarily. Each call must preserve its effects
on state and any thrown value. Calls used for asynchronous disposal
must also preserve the returned value. The entire outcome, including
the wait and allocation counts, stays equal.

How can we check that condition? [`isolated_iff`](../../examples/javascript/disposal_isolate.hthr)
shows that for a synchronous registration it is equivalent to equality
of outcomes when disposing just that one entry with a normal completion
from every initial state. `compose_tests` lifts the individual checks to
a mixed stack. This explains why an unrelated asynchronous declaration
cannot make the loop read `then` from a synchronous result.

### What the checker verifies

The [Python planner](../../scripts/ecma-import/disposal_probes.py) proposes
the stack at body entry or registration failure, each reply and post-state
during cleanup, and the final observation. Heather checks the stack against
[the registration calls](../../examples/javascript/disposal_observe.hthr).
[`witness_iff`](../../examples/javascript/disposal_witness.hthr) proves
that such a path exists exactly when running the program satisfies the
given predicate. Each step must agree with the handler. A proposed log
cannot validate itself.

No callback receives a partially constructed error chain. We can therefore
keep a list of writes and read the heap once at the end.
[`allocated`](../../examples/javascript/disposal_promises.hthr) proves
agreement with ordinary allocation at each write.
[`inspected`](../../examples/javascript/disposal_report.hthr) checks the
descriptors and prototype at arbitrary depth. The run above produced
315 equations and 114 distinct inequalities, shared across engines.

The trials model the initialized values, the body completion, and the
settlements of these particular promises. They have room for one adapted
synchronous method. This experiment leaves parsing, lexical environments,
and the scheduling of promise jobs outside the comparison.

## Which binding gets the resource?

```js
{
  using a = first, b = second
  work(a, b)
}
```

Suppose the first registration succeeds and the getter for
`second[Symbol.dispose]` throws. The getter runs before `b` is
initialized. Its effects and its exception survive. The earlier
registration of `a` remains on the block's stack. The block must
dispose it even though `work` is never reached.

Follow `scripts/ecma-import/disposal.py --show draft_value_binding`.
The [generated declaration](../../examples/javascript/resource_declarations.hthr)
resolves a name before it evaluates the initializer. Either `NamedEvaluation`
creates the function or `GetValue` reads the expression's result. For
a resource declaration, [step 5.4](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L21858)
passes the value to `AddDisposableResource`. The stack belongs to the
**base of that saved reference**. Reading the current environment now
could select another record. The next step initializes the binding in
the state returned by registration.

[`registration_order`](../../examples/javascript/declaration_registration.hthr)
proves the order for every resolved declarative handle, either
initializer path and either disposal mode. The concrete stack lives in
the same store that `resource_block` reads. [`selected`](../../examples/javascript/declaration_resource_laws.hthr)
identifies the captured method and stack just before the write.
`getter_throws` leaves the old stack at that handle. `missing_method`
and `invalid_primitive` include the state of `TypeError` allocation.
`null_input` distinguishes an unchanged stack from an appended async
entry. [`later_failure`](../../examples/javascript/declaration_using.hthr)
propagates an abrupt second binding after a successful first one.

The input is a parsed list of initialized identifiers. The importer
checks the syntax flags, restricted line breaks, cover requirement,
`BoundNames`, `IsConstantDeclaration` and shared early errors. The
list theorem reduces the remaining static checks to distinct names
and the exclusion of `let`. The caller supplies the parsed head and
the evaluation of each initializer. The general order proof takes the
resolved base as a premise. For a declaration in its own block we
can [derive the base](../../examples/javascript/live_resources.hthr)
from block entry. The [plain case](javascript-design.md#when-can-a-declaration-read-its-neighbour)
also compares `let` and `const` across editions.

## Can a getter read the new binding?

```js
function example() {
  const marker = Symbol()
  const x = "outer"
  try {
    using a = { [Symbol.dispose]() { throw marker } },
          x = { get [Symbol.dispose]() { return x } }
  } catch (e) {
    return [e instanceof SuppressedError, e.error === marker,
            e.suppressed instanceof ReferenceError, x]
  }
}
```

This returns `[true, true, true, "outer"]`. The getter runs during
registration. Its `x` is the inner binding and the write is still to
come. The first binding `a` already holds the first object. The
[proof at the comma](../../examples/javascript/live_pair.hthr)
derives both reads, including the `ReferenceError` from the second.
The failed registration leaves one method on the stack. Cleanup calls
it with the first object as receiver and no arguments.

[`suppressed`](../../examples/javascript/live_suppression.hthr) follows
that call to the two property names, values, allocation state and
restoration of the caller's scope. The same theorem applies to
`await using` and `Symbol.asyncDispose` when the first method throws
before returning. If it returns normally instead, [`after_call` and
`settled`](../../examples/javascript/live_cleanup.hthr) distinguish
the synchronous return, fulfillment and rejection. Only the async
return introduces an await here.

The theorem starts with two object identities. It assumes that the
first method lookup returns a callable without changing the state,
that the second getter executes the indicated name read and that
the first method throws. It uses the actual lookup, binding and
disposal algorithms. Object literal evaluation, getter and method
bodies, the allocator and the promise scheduler remain inputs.

Moving the read from the getter into the returned function changes
the answer. [`ready_to_call`](../../examples/javascript/live_capture.hthr)
proves that the single-resource binding now holds the receiver at
cleanup. [`nullish`](../../examples/javascript/live_null.hthr) also
tracks a `null` or `undefined` binding through initialization. There
is no method to invoke. `await using` still pauses before restoring
the outer environment.

## What does the closure see after cleanup?

```js
function retain() {
  const x = "outer"
  let read
  try {
    using x = {
      get [Symbol.dispose]() {
        read = () => x
        return x
      }
    }
  } catch (error) {
    return [x, read, error]
  }
}
const [outer, read, first] = retain()
try { read() } catch (second) {
  console.log(outer, second instanceof ReferenceError, second !== first)
}
```

This prints `outer true true`. The second read creates a fresh `ReferenceError`.
The captured binding is still waiting because registration failed. Try
changing `return x` in the getter to `return function () {}`. To observe
the normal exit as well, add `return [x, read]` after the catch. Now
`read()` returns the resource object, even after it has been disposed.

```sh
scripts/ecma-import/compare-declaration.py --engine node --replay
```

The [fixture](../../scripts/ecma-import/declaration-cases.js) compares
74 programs per engine. It varies the earlier resource, the getter
body and the disposer results. It includes `using`, `await using`, and
async lookup with a synchronous fallback. Getters record the receiver
and methods check both `this` and the empty argument list. One case
reads `a` with no inner declaration. [`after_misses`](../../examples/javascript/live_read.hthr)
uses the state left by the search to find that outer binding.

The [model](../../examples/javascript/declaration_observe.hthr) runs
a list of one to three bindings. The [certificate](../../scripts/ecma-import/declaration_probes.py)
proposes the record at entry, the state at each comma and every call,
settlement and error allocation. [`evaluated`](../../examples/javascript/resource_paths.hthr)
checks the registration path for lists of any length. [`verified`](../../examples/javascript/declaration_witness.hthr)
passes the resulting stack and completion to the disposal proof.
[`inspected`](../../examples/javascript/declaration_report.hthr) reads
both bindings and checks the stored error descriptors and prototype.
[`at_depth`](../../examples/javascript/suppressed_original.hthr) recovers
the first exception by reading `suppressed` once per wrapper, so the
identity comparison still works when cleanup also failed.

Node 24.22.3, Node 26.15.1, Chromium 156.0.8078.79, Firefox 153.5.1
and QuickJS 2026-06-04 matched all 74 predictions each. The engines
provide observations. Heather proves each prediction independently
of how many engines agreed. The comparison starts with fixed object
identities and a parsed binding list. It models these particular
callbacks, closure reads and promise settlements. It does not measure
the timing of jobs between awaits.

## How does a method get onto the stack?

```js
async function viaSync() {
  const trace = []
  const resource = {
    get [Symbol.asyncDispose]() { trace.push("first"); return null },
    get [Symbol.dispose]() {
      trace.push("second")
      return function () {
        trace.push(this === resource ? "called" : "wrong receiver")
        return { get then() { trace.push("then") } }
      }
    }
  }
  {
    await using x = resource
    Object.defineProperty(resource, Symbol.dispose, { value: undefined })
    trace.push("body")
  }
  return trace
}
viaSync().then(console.log) // ["first", "second", "body", "called"]
```

There is no later lookup of `Symbol.dispose`. Even the `then` getter
on the returned object stays untouched. The two observations have
different explanations.

### Lookup and capture

[`AddDisposableResource`](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L7261-L7287)
accepts either an initializer or a supplied method. A typed supplied
method carries a proof of callability and gets `undefined` as its receiver.
An initializer goes through these cases.

| Input | `using` | `await using` |
| --- | --- | --- |
| `null` or `undefined` | No entry | Entry without a method |
| Other primitive | TypeError | TypeError |
| Object | Read `Symbol.dispose` | Read `Symbol.asyncDispose` first |

The [generated lookup](../../examples/javascript/registration.hthr) uses
the existing `GetMethod` translation. It reads the property with the
initial object as the receiver. Only `null` or `undefined` permit
falling back to `Symbol.dispose`. If the first getter mutates the object,
the second read sees that change. A throwing getter propagates its error.
A non-callable value such as `false` gives a TypeError. If no method is
found after all eligible reads, registration throws a TypeError.

[`registered_iff`](../../examples/javascript/registration_add.hthr)
characterizes successful registration on an object. An old stack
becomes the old stack followed by one record with **that object**
and the method selected by the [property reads](../../examples/javascript/registration_select.hthr).
The converse constructs a successful execution from those reads.
The theorem includes the final state. [`next_call` and `previous_calls`](../../examples/javascript/registration_run.hthr)
link the result to the loop. On failure all earlier entries remain.
On success the new record will be called first if the scope ends there.
The proofs place no restriction on subsequent edits to the object.

### What the fallback awaits

The `then` getter stays untouched because
[`GetDisposeMethod`](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L7289-L7316)
creates a private adapter using `CreateBuiltinFunction`. Heather proves
that the product has the captured method, an empty name, length zero
and the current realm. On invocation it obtains a promise capability
in that realm. It calls the **captured** function with the original
receiver and no arguments.

| Result of that call | Action taken by the adapter |
| --- | --- |
| Returns any value | Call the resolve function with `undefined` |
| Throws `e` | Call the reject function with `e` |

[`resolved`, `rejected` and `ignored_result`](../../examples/javascript/registration_wrap.hthr)
establish the actual calls, including their effects, through the translated
`Call` and the [`IfAbruptRejectPromise` expansion](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L50484-L50498).
The wrapper returns the capability's promise in both cases.
The [runtime interface](../../examples/javascript/registration_inputs.hthr)
requires proofs that the intrinsic resolve and reject calls complete
normally. The caller provides the capability and promise settlement.
This leaves the promise job queue outside the theorem.

[`fallback_waits`](../../examples/javascript/registration_run.hthr)
starts with the two property reads. It proves at least one method-result
await even with arbitrary earlier and later entries and a changed
store at scope exit. More generally, consider a terminating execution.
Let *A* count async entries with a method, *F* the ones using a fallback,
*W* the awaits on method results and *E* the total cleanup failures.
The [bounds](../../examples/javascript/disposal_bounds.hthr) give

> *F* ≤ *W* ≤ *A* ≤ *W* + *E*

Every skipped method-result await costs at least one failure.
If every async method is a fallback, *W* is exactly *A*, even if all
of them throw. The separate waits on `undefined` for nullish entries
do not contribute to *W*.

```sh
scripts/capped target/release/heather check --root examples/javascript examples/javascript/registration_run.hthr
```

## A stack in registration order

[`DisposeResources`](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L7318-L7362)
is from the draft. The [excerpt](../../examples/javascript/disposal-draft.html)
includes the resource record table and the definition of a
`SuppressedError` instance. It also includes both registration operations
and the promise shorthand, with separate pins for the full document
and the selected bytes. These rules are outside the 2026 release count.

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
[Registration](#lookup-and-capture) supplies the records. A caller
provides initializer values, the behavior of user code and promise settlement. The [ordinary heap](#how-the-wrappers-are-built)
provides a concrete implementation of suppression.

## When does a block restore its caller?

```js
async function caught(log) {
  try {
    await using x = null
    throw log
  } catch (e) {
    log.push(e === log ? "caught" : "other")
  }
}
const log = []
const done = caught(log)
log.push("outside")
done.then(() => console.log(log.join(", ")))
```

Node 24.22.3, Node 26.15.1 and QuickJS 2026-06-04 print `outside, caught`.
Replacing `await using` with `using` gives `caught, outside`. There is
no method to call in either case. The asynchronous declaration still
records a wait, even when the body throws.

Compare the two rules at their respective pins.

```sh
scripts/ecma-import/translate.py --show block
scripts/ecma-import/disposal.py --show block
scripts/capped target/release/heather check --root examples/javascript examples/javascript/resource_null.hthr
```

The [2026 translation](../../examples/javascript/statement_blocks.hthr)
saves the running lexical environment, creates a declarative record
and instantiates the declarations before entering the body.
[`opened`](../../examples/javascript/statement_frame.hthr) identifies the
outer link, the exact set of local names and the state after creating
the functions. The proof of `BlockInit::start` uses the block's early
error checks to rule out a failed instantiation. With a fresh supply,
the new handle was previously unused and is distinct from the caller's.
All other records are retained.

On exit the original handle becomes current again. This does not undo
a write or replace a throw with a normal result. For bodies whose
continuations respect the relation `After`,
[`restored`](../../examples/javascript/statement_restore.hthr) gives
the complete trace for **every finite sequence of resumptions**. A
suspended state is unchanged. Only the lexical handle of the terminal
state changes. `run_respects` covers arbitrary ordinary transitions and
`pause_after` extends the proof through another suspension.

The [draft](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L21640-L21650)
inserts a call to `DisposeResources` between body evaluation and restoration.
[The generated block](../../examples/javascript/resource_blocks.hthr)
reads the stack belonging to the environment it entered. A method may
throw, its result may later reject, or an `Await(undefined)` may delay
restoration. The [continuation interpreter](../../examples/javascript/disposal_driver.hthr)
exposes both kinds of wait. [`agrees`](../../examples/javascript/disposal_direct.hthr)
recovers the final completion and state from `execute` when the driver
provides answers immediately.

* [`release_agrees`](../../examples/javascript/resource_exit.hthr)
  compares the two rules on a shared body. The body must leave this
  block's stack empty whenever it exits. A driver may suspend and the
  observation may be equality of finite traces.
* [`pause_visible`](../../examples/javascript/resource_null.hthr)
  shows why the condition matters. Registering `null` or `undefined`
  asynchronously adds exactly one pause. The block is still current at
  the pause. Its continuation restores the caller on the **resumed**
  state, with the original completion. The theorem also runs the same
  computation with disposal omitted and gets an immediate finish.

The block takes an accepted statement list and its evaluation as inputs.
The nullish example applies `AddDisposableResource` to an already evaluated
initializer. The proof covers the pause and resume boundary. The example's
surrounding async function, catch binding and job queue are external.

### What remains reachable after exit?

```js
function leave(toss) {
  "use strict"
  {
    function f() { return f }
    if (toss) throw f
    return f
  }
}
const returned = leave(false)
try {
  leave(true)
} catch (thrown) {
  console.log(returned() === returned, thrown() === thrown, returned !== thrown)
}
```

All three shells print `true true true`. The
[escape theorem](../../examples/javascript/statement_escape.hthr)
stops just before the calls in this example. It reads a function binding
and returns or throws its value. After restoration the object still holds
the block's lexical handle and the original private environment. Reading
the name through that saved record gets the very same object. The proof
allows preceding declarations to allocate their own prototypes and
uses the last declaration of the name when the web rules permit duplicates.

## Following and correcting a draft step

```sh
scripts/ecma-import/disposal.py --show GetDisposeMethod
scripts/ecma-import/disposal.py --source-map
```

Each of the 110 source steps has a numbered path, a line and column span
in the excerpt, a line in the original `spec.html` and a link to the
implementing function in Heather. Use `--draft` with the full document
to verify all upstream lines. For instance, step 6 of `GetDisposeMethod`
is [line 7304](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L7304).
It selects the synchronous key if the async lookup returned `undefined`.

The [regression test](../../scripts/ecma-import/test.py) replaces that
key with `%Symbol.asyncDispose%`. The generated model still type-checks.
[The selection theorem](../../examples/javascript/registration_select.hthr)
fails because the second read now uses the wrong key. A `Correction` at
path `(6,)` changes only that step and the same theorem checks again.

This is a synthetic error. The pinned draft needs no such edit. Keep
reviewed edits for this pin in `disposal.CORRECTIONS`. The importer
uses the [release correction rules](javascript-design.md#correcting-a-rule-without-forking-the-model)
before parsing. It records each reason in the generated file and shows
both steps in the trace and JSON. For an edited rule the independent
ESMeta check still uses the unedited interpretation, so a local repair
cannot pass as upstream agreement.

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
the revision, signatures, source steps and every field of the extracted
JSON trees. It projects both property names and each flag independently.
The [registration projection](../../scripts/ecma-import/registration_tree.py)
checks the two symbol lookups, the closure capture, its arity and each
argument to the resolve and reject functions. Together the readers track
110 steps across the loop, both registration operations, the shorthand,
environment creation, nonempty blocks and seven declaration rules.
The [declaration projection](../../scripts/ecma-import/resource_declaration_tree.py)
uses the draft grammar's actual production indices and optional children.
ESMeta leaves the derived left child in the comma rule unparsed. The
reader requires that sentence verbatim. The other 30 declaration steps
have structured nodes.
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

## What does the first await send back?

There are two ways for `await x` to reach a catch clause. A throwing
`constructor` getter on a branded promise can get there before the
caller continues. A rejection gets there later, on a reaction job.
The following code uses the same exception in both cases.

```js
async function compare() {
  const trace = []
  const token = {}
  const bad = Promise.resolve(1)
  Object.defineProperty(bad, "constructor", {
    get() { trace.push("get"); throw token }
  })
  async function run(x) {
    try {
      await x
    } catch (e) {
      if (e !== token) throw e
      trace.push("caught")
    }
  }
  const first = run(bad)
  trace.push("caller")
  try {
    await first
  } catch (e) {
    if (e !== token) throw e
    trace.push("outer")
  }
  const second = run(Promise.reject(token))
  trace.push("caller")
  await second
  return trace.join(" ")
}
compare().then(x => console.log(x), e => console.log("uncaught", e))
```

| Engine | Trace |
| --- | --- |
| Node 24.22.3 and 26.15.1, Chromium 156.0.8078.79, SpiderMonkey 128.14, Firefox 153.5.1 | `get caught caller caller caught` |
| QuickJS 2026-06-04 | `get caller outer caller caught` |
| QuickJS 2025-04-26 | Exited reporting a possibly unhandled rejection |

[PromiseResolve](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L51177-L51198)
first checks the promise brand. The `? Get` can throw. In this case
`Await` never installs either reaction. [`immediate_catch`](../../examples/javascript/async_catch.hthr)
places the original exception and the getter's final state at the
entrance to the handler. Without the catch, [`constructor_throw`](../../examples/javascript/async_laws.hthr)
runs the rejection function in the caller before `AsyncBlockStart` returns.

In the second case, `PromiseResolve` reuses the promise. [`before_reaction`
and `delayed_catch`](../../examples/javascript/async_catch.hthr) first
yield control, then run that same handler with the state at resumption.
The engine table records direct observations. The proofs quantify over
the getter, the handler and the intervening effects. They leave the
outer JavaScript driver and choice of jobs to the host.

### Two checks at one transfer

The [draft](../../examples/javascript/async-draft.html) has a separate,
internal problem at an actual suspension. Follow
[tc39/ecma262#3435](https://github.com/tc39/ecma262/issues/3435) in
the source map. Here `~empty~` is an absent payload. `~unused~` is a
present specification value. JavaScript `undefined` is a third case.

| Boundary | Pinned draft | Local experiment |
| --- | --- | --- |
| `Await` step 8 calls `RunCallerContext` | `~empty~` | `~unused~` |
| Parameter permits that input | Yes | Yes, after widening its type |
| `RunSuspendedContext` permits the returned normal completion | No | Yes |
| `AsyncBlockStart` step 4 sees `~unused~` | No | Yes |

[`draft_mismatch`](../../examples/javascript/async_laws.hthr) exhibits
the actual transfer and failed assertion for any successful resolution
of a directly awaited value. A failed assertion has no ECMAScript throw
to catch. `signature_matters` checks why changing just the last step of
`Await` would fail earlier. `repaired` checks the two edits together.
The initial `NormalCompletion(~empty~)` sent *into* the nullary body
and the public `undefined` returned by either reaction remain unchanged.
The experiment is local. No engine observation can identify this
internal marker.

[`all_reactions`](../../examples/javascript/async_items.hthr) covers
an arbitrary nonempty sequence of awaited value or reference operands,
followed by a named export in a linked module. It uses the corrected
protocol and requires both capability calls to return normally on the
arguments they receive. Each pause and each final return restores the
current caller. [`reaction_restores`](../../examples/javascript/async_safe.hthr)
lets the next caller have a different context and store, with no
assumption that a pending job ever runs.

```sh
scripts/ecma-import/async_context.py --draft "$DRAFT" --show Await
scripts/ecma-import/async_context.py --amended --show RunCallerContext
scripts/ecma-import/async_context.py --amended --source-map
scripts/capped target/release/heather check --root examples/javascript examples/javascript/async_catch.hthr
scripts/ecma-import/async_tree.py "$EXTRACT" --replay
```

`DRAFT` is the complete `spec.html` at `db75a09a`. Omit `--draft` to
use the checked-in extract. Both commands check both definitions.
`--amended` selects the comparison view of the index. The [reader](../../scripts/ecma-import/async_context.py)
uses the existing step correction machinery and separately checks
the original parameter type. Use `--write` to refresh
[async control](../../examples/javascript/async_context.hthr) and
[promise resolution](../../examples/javascript/promise_resolve.hthr).

`EXTRACT` is `logs/extract` at the same pin. The [second reader](../../scripts/ecma-import/async_tree.py)
compares ten rules and 68 numbered steps. Seven `YetExpression` nodes
carry exact prose for transfers or assertions. ESMeta also erases the
nullary restriction in the type of the async body. The primary reader
checks it at both sites. Both Rust kernels accepted the 16 independent
equations on the unedited rules. All 20 type-correct mutations to the
generated definitions broke a client proof.

[Inputs](../../examples/javascript/async_inputs.hthr) still supply
`NewPromiseCapability`, the promise state slot, effects of
`PerformPromiseThen`, and the host's execution of reactions. Built-in
creation, `GetValue`, `Get`, `Call`, the brand test, promise resolution,
the transferred completions, and the two invocation paths through
`AsyncBlockStart` use checked definitions.

## Does exporting a binding change disposal?

Two files isolate another disagreement. The importer can observe a live
binding after evaluation of its dependency. During evaluation `before`
is still zero.

```js
// resource.mjs
export let count = 0
using r = { [Symbol.dispose]() { count++ } }
export { r }
export const before = count
```

```js
// main.mjs
import * as dep from "./resource.mjs"
console.log([dep.before, dep.count])
```

| Engine | Without `export { r }` | With `export { r }` |
| --- | --- | --- |
| Node 24.22.3 and 26.15.1, Chromium 156.0.8078.79 | `[0, 1]` | `[0, 0]` |
| Firefox 153.5.1 | `[0, 1]` | `[0, 1]` |
| QuickJS 2026-06-04 | `[0, 1]` | Syntax error on the export |

The same table holds with `await using` and the same synchronous method,
and with `await using` and `async [Symbol.asyncDispose]() { await 0; await 0; count++ }`.
The browsers loaded the two texts as modules using Blob URLs.

The draft [binding rule](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L21845-L21860)
registers the resource before binding initialization. Without top-level
await, [ExecuteModule](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L29022-L29052)
disposes the module environment's stack after evaluation.

With top-level await, the same method passes a parse node to
[AsyncBlockStart](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L52474-L52510).
[Module evaluation](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L29418-L29444)
and the async closure have no explicit disposal step before settlement.
That leaves a discrepancy at this revision with the lifetime described
for [Disposable](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L49977)
and [AsyncDisposable](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L50010).
Neither execution path tests whether `r` is exported. The
[named export proof](javascript-design.md#does-a-named-export-change-evaluation)
checks the local names and evaluation of the items after linking.
[`named_using`](../../examples/javascript/module_registration.hthr)
continues through the choice of exit path, including cleanup, settlement
and any subsequent waits.

Keep the linked environment, caller and final item fixed. Insert
`export { r }` between a single `using` or `await using` declaration
and that item. For an already evaluated initializer, registration can
call a getter, mutate the store or throw. The two runs have the same
method result, and [the same observations](../../examples/javascript/module_equivalent.hthr)
after every finite sequence of reaction inputs. Those observations
include the store and, at each pause, the promise and handlers. Even
the state and caller supplied by a later job can vary along the path.
The more general `export_before_last` requires a continuation property
of the prefix. [Await expressions](../../examples/javascript/module_reactions.hthr)
satisfy it too. The proof allows the last item to suspend or fail.

This comparison holds the linking result fixed. It makes no claim
about a consumer asking for a name that exists in only one version,
or the evaluation order of the dependency graph.

### What does the importer see after cleanup?

Change the method to an assignment and use two named imports. This
removes arithmetic and the module namespace object from the question.

```js
// resource.mjs
export let count = 0
using r = { [Symbol.dispose]() { count = 1 } }
export { r }
export const before = count
```

```js
// main.mjs
import { before as saved, count as current } from "./resource.mjs"
console.log([saved, current])
```

[`Counter::observed`](../../examples/javascript/module_consumer.hthr)
proves the result is **`[0, 1]` in both versions**, with or without
`export { r }`. More generally, if the initializer yields `old` and
the method assigns `new`, the pair is `[old, new]`. Neither value has
to be a Number. Both versions also leave the same store.

1. The [program](../../examples/javascript/module_program.hthr)
   evaluates `export let count` and a single `using` declaration via
   the [draft binding rules](../../examples/javascript/module_export_item.hthr).
   A successful, effect-free method lookup registers the method with
   `r`'s object as its receiver.
2. The optional named export precedes the initializer `count` in
   `export const before = count`. [`evaluate`](../../examples/javascript/module_counter.hthr)
   proves both cells contain `old` at the end of evaluation.
3. [`runs`](../../examples/javascript/module_counter_exit.hthr)
   uses `ExecuteModule` to call the registered method and restore the
   caller. Its `Calls` premise identifies the effect of that call with
   [`count = new`](../../examples/javascript/module_counter_write.hthr)
   followed by an implicit return. The proof runs `ResolveBinding`,
   simple assignment and `PutValue` and derives the updated cell.
4. The consumer [resolves both aliases](javascript-design.md#how-many-links-can-an-import-read-follow)
   in the restored context. Its two calls to `GetValue` follow the
   links to the retained record in that state.

The theorem begins with linked records, the producer's three waiting
cells, a fresh stack and the consumer's two links. It covers the
synchronous path with either launch rule. The host supplies object
creation, lookup and call behavior. The consumer observation starts
after a normal module return. This leaves linking, method compilation
and graph scheduling outside the proof.

We ran these texts using the same engines as in the table above.
Firefox printed `[0, 1]` in both cases. Both Node versions and Chromium
printed `[0, 0]` with the named export of `r` and `[0, 1]` without it.
QuickJS rejected that export and printed `[0, 1]` without it. The
same split appeared in the two `await using` variants. The asynchronous
observations require separate reasoning about module exit and jobs.
Twenty-four well-typed changes to import lookup, assignment, the
declaration order and the producer failed client proofs.

### Which corrections does an empty resource need?

The [draft](../../examples/javascript/module-exit-draft.html) and the
[comparison](../../examples/javascript/module-exit-4007.html) share
the synchronous exit. In [tc39/ecma262#4007](https://github.com/tc39/ecma262/pull/4007)
the asynchronous branch passes a closure capturing the module.
After evaluation, even on a throw, it reads the module environment's
resource stack and passes the completion to `DisposeResources`. That
change was closed without merging. See also
[tc39/ecma262#4039](https://github.com/tc39/ecma262/issues/4039).

Take a linked module with a single statement.

```js
await using r = null
```

[`null_module`](../../examples/javascript/module_null.hthr) starts with
a valid name, its uninitialized cell, an empty stack and an intrinsic
capability. It follows the binding through registration, initialization
and module evaluation. It derives the `EmptyAsync` record and the
successful resolution of `undefined` for the mandatory wait. The same
proof works for the value `undefined`. Here are the first transfers.

| Module exit | Await protocol | What the caller sees |
| --- | --- | --- |
| Draft | Draft | Resolve called immediately, `~unused~` |
| Draft | Amended | Resolve called immediately, `~unused~` |
| #4007 | Draft | Paused with `~empty~`, failed internal check |
| #4007 | Amended | Paused with `~unused~`, check passes |

[`barrier_fulfilled`](../../examples/javascript/module_pause.hthr) shows
when a callback can call Resolve in the fourth row. A rejection there
would violate `! Await(undefined)`. Awaiting a disposer result has a
different rule. [`starts_wait` and `method_rejection`](../../examples/javascript/module_await.hthr)
follow a successful call into a wait, then pass a rejection to Reject
if the body completed normally. A direct throw skips the wait. If
both body and cleanup fail, the later error takes precedence and the
earlier one becomes its suppressed error. [`sync_throw` and `reject_suppressed`](../../examples/javascript/module_contrast.hthr)
also distinguish a throw to the synchronous caller from a call to a
promise capability.

[`skips_stack`](../../examples/javascript/module_exit_laws.hthr) lets
us replace the exit stack reader by *any* function on the draft's
top-level await path with the body fixed. `unchanged_sync` proves
the two texts agree on all synchronous modules. `empty_agreement`
gives a sufficient condition on a suspending body too. It must respect
continuations that agree whenever the stack is empty at exit.

```sh
scripts/ecma-import/module_exit.py --show ExecuteModule
scripts/ecma-import/module_exit.py --proposal --show ExecuteModule
scripts/ecma-import/module_exit.py --draft "$DRAFT" --check-pr "$BASE" "$HEAD"
scripts/ecma-import/module_exit_tree.py "$EXTRACT" --proposal "$PR_EXTRACT" --replay
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_null.hthr
scripts/capped target/release/heather check --root examples/javascript examples/javascript/module_registration.hthr
```

The [importer](../../scripts/ecma-import/module_exit.py) checks the
two clauses against the [base](https://github.com/tc39/ecma262/blob/40ce6f206b5669e69bf010a38267ae24a2843404/spec.html#L29235)
before applying the [single hunk](../../examples/javascript/tc39-4007.patch).
`BASE` and `HEAD` are the full `spec.html` files from that base and the
[head](https://github.com/tc39/ecma262/blob/53e9e105b9d3981525834ba03764176889b7640f/spec.html#L29235).
`--check-pr` verifies both digests and compares the entire patched
file. Only `ExecuteModule` changes in the comparison. Registration,
disposal and async control still use the draft pin. Use `--write` to
regenerate [the model](../../examples/javascript/module_exit.hthr).

The [tree reader](../../scripts/ecma-import/module_exit_tree.py) takes
`logs/extract` at the draft and PR head. It checks 21 and 24 numbered
steps including `NewModuleEnvironment`. The linking assertion is an
exact prose match in each tree. Both Rust kernels replayed the 13
equations. All 16 well-typed mutations failed client proofs. The
inputs still include linking and instantiation, `[[HasTLA]]`, host
calls and the choice of which jobs run.

### Test262 checks

Use a checkout of [Test262 at `3bdf15a6`](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7).
The [runner](../../scripts/ecma-import/shell_tests.py) verifies all
22 folder digests before it runs any tests. This includes the three
imported fixtures and one extensionless for-of test at this revision.
Ten tests run as modules. For the six async modules a pass needs
exactly one `$DONE` success and a fulfilled import, in order. Every
test has its own process. The QuickJS build uses its module loader
and the same [realm host](../../scripts/ecma-import/qjs-realms.c) as
the other cross-realm checks.

```sh
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group disposal
cc -std=c11 -O2 -DTEST262_MODULES -I"$QUICKJS" scripts/ecma-import/qjs-realms.c \
  -L"$QUICKJS" -lquickjs -lm -ldl -lpthread -o target/qjs-modules
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine target/qjs-modules --group disposal
```

| Group | Tests | Node 26.15.1 | QuickJS 2026-06-04 |
| --- | ---: | ---: | ---: |
| `using` and `await using` including syntax | 182 | 341/350 | 347/350 |
| Both stack types and `SuppressedError` | 219 | 438/438 | 438/438 |
| Total | 401 | 779/788 | 785/788 |

Three tests import the exported resource above, with one test for each
form of initialization. Both shells failed all three. Node also accepted
escaped spellings of `using` or `await` in three parse negatives under
both strict and sloppy Script goals. The runner reports failures and
exits nonzero. Node 24.22.3 stopped during the `await using` syntax
group when a shell process terminated by signal. Its completed groups
passed 272/277 language runs and 438/438 built-in runs. To run just
the latter, use `--group disposal-builtins`.
