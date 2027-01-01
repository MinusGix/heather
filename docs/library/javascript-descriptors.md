# What does a property definition change?

An ordinary property with a getter provides three ways to see the
difference between omitting a field and supplying a default value.

```js
function tryEdit(configurable, edit) {
    const object = {}
    Object.defineProperty(object, "x", {
        get() { return 7 },
        enumerable: true,
        configurable
    })
    const ok = Reflect.defineProperty(object, "x", edit)
    return [ok, Object.getOwnPropertyDescriptor(object, "x")]
}

const completeEmpty = {
    value: undefined,
    writable: false,
    enumerable: false,
    configurable: false
}
```

| Edit | If configurable | If locked |
|---|---|---|
| `{}` | Succeeds and leaves the getter in place | Succeeds without a write |
| `{ get: undefined }` | Succeeds and removes the getter. The property remains an enumerable accessor | Fails and leaves the getter in place |
| `completeEmpty` | Succeeds and installs a non-enumerable, non-writable, non-configurable data property | Fails and leaves the getter in place |

[`PropertyDescriptor::omissions`](../../examples/javascript/descriptor_omission.hthr)
proves these results for any getter identity, setter, enumerability and
extensibility. The code illustrates how to see the difference from
JavaScript. The theorem starts with the internal descriptor and an
ordinary cell. A separate [deletion example](javascript-views.md#what-can-a-descriptor-tell-us-about-deletion)
shows why the kind of object matters too.

## How many times can a definition change a property?

Once, for a fixed internal descriptor on an ordinary object with no
intervening operations. [`ObjectHeap::define_twice`](../../examples/javascript/define_twice.hthr)
applies the definition twice. It compares the two Boolean results,
every own-property lookup, the extensibility flags, the prototype paths
and the caller's extra state. It includes refusals and the creation of
new properties.

The proof has three parts.

1. [Creation and amendment](../../examples/javascript/descriptor_stability.hthr)
   supply every requested field. When the kind changes, the editor keeps
   omitted common flags and initializes the new kind's fields from the
   attribute table. When the kind stays the same, it also keeps omitted
   values and methods.
2. Once a property supplies all the requested fields, [the guards allow
   it](../../examples/javascript/descriptor_allowed.hthr). The non-writable,
   non-configurable case tests `SameValue`, which is reflexive even for
   `NaN`. Replacing that test with strict equality breaks the proof.
3. The [cell theorem](../../examples/javascript/descriptor_repeat.hthr)
   considers both outcomes. If the first operation left the cell alone,
   the next operation sees the same input. If it installed a property,
   the next operation finds its request satisfied. The [heap
   proof](../../examples/javascript/define_twice.hthr) uses the single-cell
   write law to cover every other key and object.

There is a difference between success without a write and installing
a value that compares equal. When redefining a frozen data property
with a supplied value, validation returns the comparison result
immediately. The [command](../../examples/javascript/descriptors.hthr)
is `Unchanged` or `Refuse`. There is no `Install`, so the original
representation survives. The value model has one `NaN`. It does not
claim two particular NaN payloads can be distinguished in ordinary
property storage.

The input must be the **same descriptor record**. For example, two
calls to `Reflect.defineProperty` with the same object as their third
argument can still request different values.

```js
let i = 0
const request = { get value() { return ++i } }
const target = { x: 0 }
Reflect.defineProperty(target, "x", request)
Reflect.defineProperty(target, "x", request)
console.log(target.x) // 2
```

## From the specification to the heap

A [partial descriptor](../../examples/javascript/partial_descriptor.hthr)
has two independent optional flags. The remaining fields have five
shapes. A value may carry a writable flag, a getter may carry a setter,
and a writable flag or setter can stand alone. A generic descriptor has
none of those fields. A record with both data and accessor fields
cannot be constructed. A getter is an `Option<Option<ℕ>>` when projected
from a descriptor. `None` means omitted, `Some(None)` means an explicit
`undefined`, and `Some(Some(id))` names a function object.

The [classification and completion rules](../../examples/javascript/descriptor_kind.hthr)
use that representation. `CompletePropertyDescriptor` mutates its input
and returns the internal token `~unused~`. The translation returns the
resulting complete property. The [laws](../../examples/javascript/descriptor_laws.hthr)
prove the three-way partition, preservation of supplied fields,
round-trip on complete properties and idempotence of completion.

[Validation](../../examples/javascript/define_property.hthr) uses three
helpers generated from the same clause. `create` gets defaults from
[the property attribute table](https://tc39.es/ecma262/2026/#table-object-property-attributes).
`early_return` handles steps 11 through 22. `amend` implements the
edits in step 23. Validation produces a command before it runs a writer.
`IsCompatiblePropertyDescriptor` has no target, so its command can
report success without changing the heap. The
[ordinary store proof](../../examples/javascript/property_store.hthr)
equates its Boolean with the result for a real target given the same
extensibility and current descriptor.

The generated `OrdinaryDefineOwnProperty` sequences two potentially
throwing calls before this pure decision. Its ordinary instance uses
the translated own lookup and the heap's extensibility flag.
[`DataChange::specialization`](../../examples/javascript/define_specialization.hthr)
connects the existing two edits used by `OrdinarySet` to the general
algorithm for any current property, including an accessor. It equates
the actual commands. [`ObjectHeap::assignment`](../../examples/javascript/define_cells.hthr)
then equates the result and state on the ordinary heap.

## When can we hide a property?

```js
const o = { a: 1, b: 2 }
Object.preventExtensions(o)
const hide = value => ({ value, writable: true, enumerable: false, configurable: true })
Reflect.defineProperty(o, "a", hide(3)) // true
Reflect.defineProperty(o, "c", hide(4)) // false
Object.keys(o)                          // ["b"]
Reflect.ownKeys(o)                      // ["a", "b"]
```

The [internal operation](https://tc39.es/ecma262/2026/#sec-createnonenumerabledatapropertyorthrow)
used by the specification builds this same descriptor. It asserts a
stronger condition on its inputs. The ordinary receiver must be extensible
and all of its own properties must be configurable. This lets callers
use the result without a throw check.

[`Hidden::ordinary`](../../examples/javascript/hidden_property.hthr)
discharges that obligation. [`success_iff`](../../examples/javascript/hidden_property.hthr)
also gives an exact test for the underlying definition on **any** ordinary
receiver, including the object in the example.

| Own property before the definition | Condition for success |
| --- | --- |
| Absent | The receiver is extensible |
| Data or accessor | That property is configurable |

In the second row the new descriptor always requests configurability.
A locked property therefore fails even if its value already matches.
In the model the failing definition throws a `TypeError`. The console
example uses `Reflect.defineProperty` to expose the Boolean decision.

[`Hidden::both`](../../examples/javascript/hidden_fields.hthr)
proves the assertion still holds for a second definition. Two distinct
fresh keys appear in creation order and keep their two values. Repeating
the first key replaces the value without moving the key. The order here
is the creation history used by [ordinary key enumeration](#which-keys-move).
Array indices and symbols still have their own ordering rules.

```sh
scripts/ecma-import/translate.py --show CreateNonEnumerableDataPropertyOrThrow
scripts/capped target/release/heather check --root examples/javascript examples/javascript/hidden_fields.hthr
```

## Which getter wins?

An object passed as the third argument to `Object.defineProperty` or
`Reflect.defineProperty` is itself a little program. Here two ordinary
getters throw different values.

```js
const attrs = {
    get enumerable() { throw "e" },
    get configurable() { throw "c" }
}
Reflect.defineProperty({}, "x", attrs)
```

The [specified order](https://tc39.es/ecma262/2026/#sec-topropertydescriptor)
is `enumerable`, `configurable`, `value`, `writable`, `get`, `set`.
For each name, `HasProperty` can find an inherited field. Only a positive
answer leads to `Get`, with the original attributes object as the receiver.
The first getter throws `"e"`. Moving it to the prototype leaves both
the exception and the receiver unchanged. [`first_exception`](../../examples/javascript/descriptor_pair.hthr)
proves this for arbitrary thrown values and property keys, with the exact
resulting heap, including the call log. The second getter never runs.

Now let the first getter **install** the second.

```js
const target = {}
const desc = {
    get enumerable() {
        return Reflect.defineProperty(this, "configurable", {
            configurable: true,
            enumerable: true,
            get() { throw "c" }
        })
    }
}
try {
    Reflect.defineProperty(target, "x", desc)
} catch (reason) {
    // reason === "c"
}
Object.hasOwn(desc, "configurable") // true
Object.hasOwn(target, "x")         // false
```

[`newly_installed`](../../examples/javascript/descriptor_install.hthr)
proves the two public calls stop in the heap left by the new getter.
The [observation](../../examples/javascript/descriptor_observation.hthr)
checks the thrown value, both receivers, empty argument lists, absence of
`x` and the surviving accessor on `desc`. The getter body uses the ordinary
definition method with the inner literal already represented as a record.
The outer descriptor comes from actual lookups. A snapshot of its keys
at the start would miss the exception.

### Where the checks happen

1. [Convert the key](../../examples/javascript/define_arguments.hthr)
   after checking the target. If this throws, no descriptor fields have
   been read. Otherwise read them in the state left by conversion.
2. [Read the attributes](../../examples/javascript/public_define.hthr).
   `get` and `set` must be callable or `undefined` when present.
   [`reject_before_setter`](../../examples/javascript/descriptor_errors.hthr)
   shows that a bad `get` stops the scan before `set`. But
   `{ value: undefined, get: undefined }` passes the callability check.
   A throwing `set` read still wins over the eventual mixed-record error.
3. Test whether the six results form a descriptor. The
   [record laws](../../examples/javascript/descriptor_inputs.hthr)
   show that exactly the mixed inputs fail and all supplied fields
   survive success. Representing an already valid descriptor as six
   options and checking it recovers the same record, including omissions.
4. Call the target method. [`object_via_reflect`](../../examples/javascript/define_public_laws.hthr)
   relates the two public APIs for any method. A true answer returns
   the original target from `Object.defineProperty`. A false answer
   allocates a TypeError on the heap **after** the call. An abrupt
   completion passes through unchanged, including the state.

Even a [TypedArray](javascript-views.md#can-a-successful-definition-leave-no-element)
index known to be invalid cannot bypass step 2.
[`TypedTarget::minus_reads`](../../examples/javascript/typed_public.hthr)
reduces a Reflect definition at the string `"-0"` to converting
the descriptor, then returning false on normal completion.
`repeated_definition` accounts for both descriptor reads if value
conversion on the first call makes an element disappear. The second
read can return a different record. The theorem needs the index to
remain invalid through this second read.

### Comparing the order

```sh
scripts/ecma-import/compare-publicdefine.py --engine node --replay
scripts/ecma-import/compare-publicdefine.py --engine qjs --pair-only --replay
```

[Eight ordinary cases](../../scripts/ecma-import/descriptorpair-cases.js)
vary the entry point, own or inherited first getter, and whether it
throws or installs the other getter. [Another 224](../../scripts/ecma-import/publicdefine-cases.js)
use a proxy for the attributes object. Each test supplies a **sequence**
of answers. The proxy logs the actual keys and receivers requested by
the engine. Per entry point there are 64 presence masks, 28 non-mixed
masks on a non-extensible target, twelve throw points, six invalid
accessor cases and two additional payloads. The target starts empty.
The model supplies the proxy's responses through `HasProperty` and `Get`.
The ordinary examples need no proxy semantics.

The [generator](../../scripts/ecma-import/public_define_probes.py)
proposes intermediate heaps and results. [`Eval::step`](../../examples/javascript/eval_step.hthr)
and [`checked_trace`](../../examples/javascript/descriptor_trace.hthr)
check each step against the translated operation. On a throw the
certificate must close at exactly that state. A disagreement also
requires a proof that the observed result differs from the checked one.
A nonzero exit status reports disagreements or a failed check.

QuickJS 2025-04-26 read `configurable` before `enumerable`.
It threw `"c"` in the first example. In the second it returned
success and created a non-writable, enumerable, non-configurable data
property with value `undefined`. All eight ordinary cases differed.
Across the 224 proxy cases the access log always differed. In 48 cases
the result or exception also differed. In 62 the installed property
differed. Both changed in 26, so 84 differences were visible without
inspecting the log. Chromium 156, Firefox 153.5.1, SpiderMonkey 128
and both Node builds agreed on all 232 observations each.

The `public-define` group in [the Test262 runner](../../scripts/ecma-import/shell_tests.py)
covers [1,131 Object files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/defineProperty)
and [12 Reflect files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Reflect/defineProperty).
The runner checks the hashes of the scripts and their helpers. On Node
it runs each test in a fresh realm because these tests can modify the
prototypes used by the host's own I/O. QuickJS passed 2,268 runs and
lacked resizable buffers for six. SpiderMonkey and both Node builds
passed all 2,274 runs each. These counts describe those directories
at the pinned revision. A pass there does not settle getter order.

## Can two ownership tests disagree?

```js
const key = {
  get [Symbol.toPrimitive]() {
    throw null
  }
}
Object.hasOwn(key, Symbol.toPrimitive)                 // true
Object.hasOwn(null, key)                               // throws TypeError
Object.prototype.hasOwnProperty.call(null, key)        // throws null
Object.prototype.propertyIsEnumerable.call(null, key)  // throws null
```

Run the throwing lines separately. The first call asks about the
accessor itself, which is an own property. The other calls would have
to convert `key` to a property key. `Object.hasOwn` rejects `null` first.
The two prototype methods try to convert `key` first, so the getter
runs and its exception wins.

This difference follows from the order of the first two lines of
[the generated operations](../../examples/javascript/public_lookup.hthr).
The [text reader](../../scripts/ecma-import/display_model.py) records
the order in the spec. An [independent reader](../../scripts/ecma-import/display_tree.py)
recovers it from ESMeta's tree. Both check which value each conversion
takes, where the step identifier belongs and where exceptions propagate.
Swapping the conversions still gives a well-typed term. It breaks the
[priority proof](../../examples/javascript/own_priority.hthr).

[`counterexample`](../../examples/javascript/own_example.hthr) constructs
a valid creation log and the accessor descriptor. `priority` records one
getter call with the key object as receiver and no arguments, or one
allocation of a `TypeError` with no getter call. It works for `undefined`
as well as `null` and any identity for the well-known symbol. Both Node
versions, both QuickJS versions and SpiderMonkey 128 gave these results.

### When can I change the call?

For fixed arguments and the original built-ins,
[`different_own`](../../examples/javascript/own_agreement.hthr) proves
that disagreement requires a primitive receiver **and** an object key.
An object receiver or primitive key suffices for agreement. The
comparison includes exceptions and the final state. It assumes the same
initial state, conversion methods and internal lookup in both runs.
It does not cover changes to the expressions that compute the arguments,
or a shadowed `hasOwnProperty`.

[`same_effects`](../../examples/javascript/own_queries.hthr) relates the
two prototype methods even when the key or the internal method can
throw. Both leave the same state and throw in exactly the same cases
with the same value. A true enumerability result implies ownership.
The converse fails on a hidden property, such as a function's
[own prototype](javascript-functions.md#can-an-own-property-distinguish-the-generators).

[`ordinary` and `logged`](../../examples/javascript/own_ordinary.hthr)
specialize the result to a String or Symbol key on an ordinary object.
All three calls consult its own descriptor and preserve the entire
heap. An inherited property contributes nothing. Neither a getter on
the object nor one on its prototype runs during this test.

## What can a descriptor trap change?

Suppose the target has a non-configurable writable property `x` with
value `1`. A proxy can report `2`. Can it also report that the property
is read-only? Try the calls separately.

```js
const target = {}
Object.defineProperty(target, "x", {value: 1, writable: true})
function read(writable) {
  const proxy = new Proxy(target, {
    getOwnPropertyDescriptor() { return {value: 2, writable} }
  })
  return Object.getOwnPropertyDescriptor(proxy, "x").value
}
read(true)   // 2
read(false)  // throws TypeError
```

Ordinary redefinition could make this property read-only. The
[proxy rule](../../examples/javascript/proxy_lookup.hthr) imposes an
extra test. A proxy reporting a non-configurable read-only property
must already have observed one on the target. Omitting `writable`
from the object above has the same effect as `false`. Completion fills
in the field **before** the compatibility test.

[`ProxyGet::exact`](../../examples/javascript/proxy_get_class.hthr)
classifies a possible report by five cases. Take the two descriptors,
using absence for a missing property. Apply the table to each with the
same extensibility answer. The report passes exactly when the two cases
and all the information they retain coincide.

| Case | Applies to | Information retained |
| --- | --- | --- |
| Absent | Missing on a non-extensible target | Absence |
| Flexible | Configurable, or missing on an extensible target | No other fields |
| Mutable data | Non-configurable, writable data | Enumerability |
| Frozen data | Non-configurable, read-only data | Enumerability and value by `SameValue` |
| Fixed accessor | Non-configurable accessor | Enumerability and both method identities, including missing methods |

For the first two rows, an extensible target can hide or acquire a
reported configurable property. A non-extensible one can still change
the reported attributes of an existing configurable property.

### When are the observations taken?

[`success`](../../examples/javascript/proxy_get_path.hthr) gives
necessary and sufficient conditions for a live proxy to return a
descriptor or absence, including the final state.

1. Capture the target and handler, then look up the trap. A missing
   trap delegates with the state left by looking it up.
2. Call the trap with the handler as `this` and the target and key as
   arguments. Reject a primitive result other than `undefined` before
   any target lookup.
3. Read the target's descriptor in the state left by that call. If the
   trap reported `undefined`, absence on the target succeeds immediately
   and a non-configurable property fails immediately. Only the remaining
   case queries extensibility.
4. For an object result, query extensibility, then convert the returned
   object to a descriptor. Getters can run here. Complete the record
   and compare it against the **earlier** observations.

The [field proof](../../examples/javascript/proxy_get_laws.hthr)
discharges the assertion about the target's `writable` field. An
accessor on a non-configurable target would already have failed the
data compatibility test. The [classification proof](../../examples/javascript/proxy_get_fixed.hthr)
uses the generated `IsCompatiblePropertyDescriptor` on the completed
record.

### What does nesting change?

For a nonempty list of descriptor checks whose reports feed the next
check, [`stack_iff`](../../examples/javascript/proxy_get_stack.hthr)
gives an exact answer. Classify the endpoints as extensible if **any**
check saw an extensible target. Otherwise use the non-extensible
classification. Equality suffices because the intermediate reports can
place the only change at an open layer, or at the last layer if all are
closed. This is a statement about allowed reports. It does not say
that particular JavaScript handlers can produce every such sequence.

The [execution proof](../../examples/javascript/proxy_get_terminal.hthr)
also covers real method dispatch in the model. Each layer installs
`[[GetOwnProperty]]` and `[[IsExtensible]]` at one address. Each method
reads revocation status anew. `descend` follows the selected addresses,
using the state after the handler lookup and any trap call at each
level. On success the terminal method returned a descriptor or absence
at **that** address and state. The outer answer preserves its class
under the extensible classification. If the base methods never report
extensibility, the stronger classification holds too.

[`public_fixed`](../../examples/javascript/proxy_get_public.hthr)
specializes this to `Object.hasOwn`, `hasOwnProperty` and
`propertyIsEnumerable` on object receivers with String or Symbol keys.
If the terminal property was non-configurable when read, all three
predicates agree with that observation on successful runs. This allows
side effects before and after the read, including a trap revoking a
proxy. The model uses finite overlays. Calls into user code and the
initial method table are parameters.

## Can the trap change a frozen value?

Try changing just the sign of zero.

```js
const target = Object.defineProperty({}, "x", {value: +0})
const proxy = new Proxy(target, {
  getOwnPropertyDescriptor() { return {value: -0} }
})
Object.getOwnPropertyDescriptor(proxy, "x") // throws TypeError
```

The two values compare equal under `===`. Here the rule uses
[`SameValue`](../../examples/javascript/equality.hthr), which distinguishes
the zeros and equates `NaN` with itself. The target created above is
extensible. Its `x` property is non-configurable and non-writable.

```sh
scripts/ecma-import/compare-ownership.py --engine node --replay
scripts/ecma-import/compare-ownership.py --engine node --test262 "$TEST262"
```

The [fixture](../../scripts/ecma-import/ownership-cases.js) runs five
queries against the same stable cells. The [model](../../examples/javascript/ownership.hthr)
starts each operation in the initial heap. Accessor identities can be
read but calling either stored accessor in the fixture is an error.
A callable trap returns a constant. It can return an object with omitted
fields, so a reported descriptor can differ from its completion. There
are separate cases for revocation, absent or null traps, non-callable
methods, a primitive result and a report of absence.

- `Object.hasOwn`, `hasOwnProperty` and `propertyIsEnumerable` return
  Booleans or throw.
- `Object.getOwnPropertyDescriptor` and `Reflect.getOwnPropertyDescriptor`
  each throw, return `undefined` or return an object. The comparison
  reads the six possible own fields on that object. It compares values
  and the attributes of the field cells themselves. It omits key order
  and the identity of the fresh result object.

[`Ownership::evaluate`](../../examples/javascript/ownership_observation.hthr)
reduces the five public calls to a permission check. It uses
[ordinary reads and descriptor conversion](../../examples/javascript/ownership_input.hthr),
[trap dispatch](../../examples/javascript/ownership_route.hthr),
[the target checks](../../examples/javascript/ownership_verdict.hthr) and
[construction of the public results](../../examples/javascript/ownership_display.hthr).
The [Python predictor](../../scripts/ecma-import/ownership_probes.py)
suggests answers. Heather checks the equations and an inequality for
each distinct disagreement. `--replay` checks the generated proof bundle
in both Rust kernels. The model covers these operations. It assumes the
fixture's initial cells, the encoding of identities and the observations
made by the host.

The [541 cases](../../scripts/ecma-import/ownership_cases.py) have 407
throws, 12 reports of absence and 122 present properties. The following
counts are for the tested builds. One case counts as agreement only if
all five results agree.

| Runtime | Cases matching Heather |
| --- | ---: |
| Node 24.22.3 and 26.15.1 | 541 each |
| SpiderMonkey 128.14.0 | 541 |
| Chromium 156.0.8078.79 and Firefox 153.5.1 | 541 each |
| QuickJS 2025-04-26 | 498 |
| QuickJS 2026-06-04 | 541 |

On 17 inputs the older QuickJS accepted a different frozen value,
including the example above. On 26 it accepted different accessor
identities on non-configurable properties. All 43 results were
reproducible in the standalone shell and the realm host. The command
exits unsuccessfully on a proved mismatch. Inspect
`target/ecma/ownership_checked.hthr` for the equations and inequalities.

The [pinned Test262 group](../../scripts/ecma-import/shell_tests.py) adds
21 proxy files, 62 for `Object.hasOwn`, 63 for `hasOwnProperty` and 16 for
`propertyIsEnumerable`. Both Node versions, SpiderMonkey and both QuickJS
versions passed 324 runs over 162 files each. For QuickJS the two
cross-realm tests require the [realm host](../../scripts/ecma-import/qjs-realms.c).
The stock shell reports four unsupported runs. These tests execute in
the engines separately from the proof comparison.

## How many traps can distinguish two targets?

Consider two possible states of one target key. Each state specifies an
ordinary own property or absence, and whether the target is extensible.
The handler returns a **constant**, either `undefined` or a legal partial
descriptor object with plain data fields. The trap does not inspect the
target. We compare normal results and exceptions, including the six
field cells above.

[`Ownership::complete`](../../examples/javascript/ownership_separate.hthr)
says that agreement on **one selected `Object.hasOwn` call per side** is
equivalent to agreement of **all five operations for every such reply**.
The choice uses the two candidate states. It does not rely on knowing
which one a call will encounter.

1. If just one can hide the key, return `undefined`. The selected call
   returns `false` there and throws on the other.
2. Otherwise choose a side that can report a present property. Copy its
   actual descriptor. For an absent key on an extensible target choose
   a configurable data property. Either reply yields `true` on that side.
   The other accepts it exactly when both have the same class from the
   table above. If neither can report a present property they are both
   absent on closed targets and already agree.

The [classification](../../examples/javascript/ownership_signature.hthr)
adds one bit to the table, whether the key can be hidden. For example,
a non-extensible target can still have a configurable own property.
A trap can change its reported value but must report its presence.
[The witness proof](../../examples/javascript/ownership_witness.hthr)
uses only the normal return versus throw of the selected call.

**Can we choose a finite suite in advance?**
[`no_finite_suite`](../../examples/javascript/ownership_finite.hthr)
takes any list of legal constant replies and their keys. It computes a
bound above the symbol identities in their frozen data reports, then
constructs two locked properties whose values are distinct symbols
outside that range. Every listed test throws on both, even when
observing all five APIs. A reply copying the first property separates
them. This uses the model's unbounded supply of symbol identities.

Both results concern this family of constant handlers. A handler can
also inspect or change the target, delegate to it, or run getters while
the returned object is being converted. [The next example](#can-a-getter-invalidate-the-answer)
uses that last possibility.

## Can a getter invalidate the answer?

The snapshot matters even with a single proxy. Run these three calls in
order. All the objects used as records have null prototypes to exclude
inherited fields.

```js
const target = Object.create(null)
const attributes = {__proto__: null, value: 1}
const reply = {
  __proto__: null,
  get enumerable() {
    Object.defineProperty(target, "x", attributes)
    return true
  },
  configurable: true
}
const proxy = new Proxy(target, {
  __proto__: null,
  getOwnPropertyDescriptor() { return reply }
})
const visible = Function.call.bind(Object.prototype.propertyIsEnumerable)
visible(proxy, "x")   // true
visible(target, "x")  // false
visible(proxy, "x")   // throws TypeError
```

1. The trap returns `reply`. The proxy finds no `x` on the target and
   sees that the target is extensible. **Then** the getter creates `x`.
   The proxy accepts the configurable, enumerable report against the
   earlier absence.
2. The target now has a non-writable, non-enumerable, non-configurable
   property. Only `value` was specified in `attributes`.
3. The next proxy lookup sees the locked property. The getter runs
   again. [Defining the same value](../../examples/javascript/proxy_moment_write.hthr)
   still succeeds. The proxy then rejects the incompatible report.

[`ProxyMoment::counterexample`](../../examples/javascript/proxy_moment_public.hthr)
also covers the two presence tests. Either one, in place of the first
and last proxy calls, returns `true` and then throws. On the target
both presence tests return `true`. The theorem works for any property
key and stored value. It records each call's receiver and argument list,
the final cells and the error allocation. The [callback bodies](../../examples/javascript/proxy_moment.hthr)
are specified in Heather. The proof quantifies over any further callback
inside `Object.defineProperty` and uses the translated public definition,
[descriptor conversion](../../examples/javascript/proxy_moment_reply.hthr)
and [proxy lookup](../../examples/javascript/proxy_moment_path.hthr).

For other getters, [`PropertyDescriptor::read_across`](../../examples/javascript/display_inverse.hthr)
takes the states on both sides of each field read. A proof can supply
the individual effects and the exposed fields of a legal descriptor,
then recover the descriptor and final state in one step. `read_back`
is the special case in which each read leaves the state unchanged.

## When does a descriptor round trip?

A common way to preserve a property, including its flags, is to copy its
descriptor. Take two ordinary objects, a Symbol key, and a source that
owns the key. Suppose the destination is extensible and has no such key.

```js
const d = Object.getOwnPropertyDescriptor(source, key);
Reflect.defineProperty(destination, key, d);
```

The object `d` has four own properties. Each is a writable, enumerable,
configurable **data** property. Even `d.get` holds a value. Reading the
source descriptor never invokes the getter it describes. The second
line reads up to six names, including inherited ones.

| Source | Own names on `d` in creation order | Names that must be absent from its prototype chain for exact readback |
|---|---|---|
| Data | `value`, `writable`, `enumerable`, `configurable` | `get`, `set` |
| Accessor | `get`, `set`, `enumerable`, `configurable` | `value`, `writable` |

That last column is **necessary and sufficient**. It concerns the chain
of the new descriptor object starting at `%Object.prototype%`, even
when the source and destination have null prototypes. An inherited
field shadowed by an own property is harmless. Public lookup of an
absent key returns `undefined` without creating this object.

[`Display::exact`](../../examples/javascript/display_round_trip.hthr)
also covers partial internal records. Assume ordinary property methods,
a fresh allocation and callable methods for supplied functions. For
every omitted field, lookup starting at the prototype must find
nothing. This is equivalent to recovering the record with precisely
the heap left by construction. Getting back the record alone already
forces that heap. The [necessity proof](../../examples/javascript/display_presence.hthr)
uses the distinction between a missing field and a present field whose
getter returns `undefined`. Even deleting the field inside the getter
cannot undo the successful presence test.

[`Display::round_trip`](../../examples/javascript/lookup_ordinary.hthr)
applies the result to `Object.getOwnPropertyDescriptor`. The
[two public APIs agree on objects](../../examples/javascript/lookup_laws.hthr),
including the effects of converting the key before lookup. For a
primitive target, Reflect rejects it before converting the key, while
Object first attempts `ToObject`. The
[creation proof](../../examples/javascript/display_site.hthr) tracks
the fresh identity, parent, allocation record and every old cell. The
[order proof](../../examples/javascript/display_order.hthr) concerns
the sequence of creates on that object. The heap itself stores
properties by key and has no general enumeration operation.

### Can a getter change the kind?

Yes, in one direction. Give `%Object.prototype%` a `value` getter
that deletes `this.get` and `this.set` and returns `null`. If the
source has an accessor property, `this` is the new descriptor object.
Its own `get` and `set` are configurable even when the source
property is locked. By the time `ToPropertyDescriptor` looks for them
they are gone. The destination receives a data property with value
`null`, writable flag false and the original enumerable and configurable
flags. [`Display::switch`](../../examples/javascript/display_switch.hthr)
allows any returned value.

Try the opposite. A getter for `get` deletes `this.value` and
`this.writable` and returns `undefined`. Both data fields were already
read. A present `get` now mixes the two kinds, so conversion throws
`TypeError` [after the two deletions](../../examples/javascript/display_clash.hthr).
More generally [`Display::data_success`](../../examples/javascript/display_data.hthr)
shows that every successful conversion of a complete data descriptor
recovers it unchanged, for arbitrary inherited getter behavior.

```sh
scripts/ecma-import/compare-publiclookup.py --engine node --replay
scripts/ecma-import/translate.py --show FromPropertyDescriptor
```

[The probe](../../scripts/ecma-import/publiclookup-cases.js) uses a
fresh Symbol and null-prototype source and destination. It checks the
prototype and extensibility of `d`, the order and attributes of its
fields, the receiver and arguments of the inherited getter, and that
neither source method ran. It removes the temporary hook in a `finally`
block. [Heather checks](../../examples/javascript/lookup_observation.hthr)
equations for the returned identity, ordered field snapshot, completion
and installed destination cell. The error case assumes allocating a
TypeError preserves that destination cell. The proof of the error
kind is separate from the projection to a failed completion.
Receiver and invocation counts are additional checks in JavaScript.

All 128 inputs matched on QuickJS, SpiderMonkey, both Node builds,
Chromium and Firefox. In the separate `public-lookup` group, the four
shells each passed 646 runs over [310 Object files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/getOwnPropertyDescriptor)
and [13 Reflect files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Reflect/getOwnPropertyDescriptor)
at the pinned Test262 revision.

## Which keys move?

An ordinary object can have two consecutive decimal names that
follow different ordering rules. Try deleting and recreating them.

```js
const s = Symbol("s")
const obj = { [s]: true, "4294967295": 0, later: 1, "4294967294": 2, "2": 3 }
Reflect.ownKeys(obj) // ["2", "4294967294", "4294967295", "later", s]

delete obj["4294967294"]
obj["4294967294"] = 4
Reflect.ownKeys(obj) // ["2", "4294967294", "4294967295", "later", s]

delete obj["4294967295"]
obj["4294967295"] = 5
Reflect.ownKeys(obj) // ["2", "4294967294", "later", "4294967295", s]
```

The first move is invisible. The second key crosses `later` but
stays before `s`, even though the symbol was created first.

The [source reader](../../scripts/ecma-import/key_schema.py)
checks the definitions of property name, integer index and array
index in the [Object type](https://tc39.es/ecma262/2026/#sec-object-type).
An integer index is a canonical numeric string for an integer
from positive zero through 2⁵³ − 1. An array index stops at 2³² − 2.
So `"4294967295"` is an integer index but belongs with the ordinary
names in this traversal. `"-0"`, `"00"` and `"1.0"` also stay there.

[The executable test](../../examples/javascript/index_name.hthr)
uses at most 16 UTF-16 code units to guess a natural number. It
checks the bound and compares the complete original string with
the printed decimal digits. This last comparison rules out aliases,
trailing units and collisions in the low bytes.
[`PropertyKey::integer_iff`](../../examples/javascript/key_indices.hthr)
proves agreement with `CanonicalNumericIndexString` for any numeric
parsing policy and the exact [index printing
specialization](../../examples/javascript/decimal_keys.hthr).
[`PropertyKey::array_iff`](../../examples/javascript/key_spelling.hthr)
then imposes the second bound.

The [generated traversal](../../examples/javascript/property_keys.hthr)
sorts only the array indices. It appends the other strings in creation
order and then the symbols in creation order. Enumerability plays no
role. The proof works even for a proposed history with repetitions.

* [`KeyHistory::perm`](../../examples/javascript/key_partition.hthr)
  accounts for every key with its multiplicity. [`sorted`](../../examples/javascript/key_rank.hthr)
  establishes numeric order and [the projection laws](../../examples/javascript/key_groups.hthr)
  preserve each chronological subsequence.
* [`indistinguishable`](../../examples/javascript/key_equivalence.hthr)
  proves that two histories have identical enumerations exactly when
  they are permutations with the same non-index string subsequence and
  the same symbol subsequence. Enumerating the output again fixes it.
* [`KeyLog`](../../examples/javascript/key_history.hthr) pairs a heap
  with the live keys of each object. It starts empty. The [ordinary
  methods](../../examples/javascript/key_store.hthr) preserve uniqueness
  and agreement with the heap. Erasing the history recovers the earlier
  definition and deletion results, including refusals.
* [`KeyLog::redefine` and `recreate_iff`](../../examples/javascript/key_recreate.hthr)
  distinguish redefining a present key from removing and recreating it.
  Redefinition always preserves its position. Given a configurable
  property and an extensible object, recreation preserves the enumeration
  exactly when the property is an array index or is already last in its
  own chronological group.

These laws concern ordinary internal methods. Proxies can supply a
different order, and integer-indexed exotic objects use their own
enumeration algorithm.

### Checking the order against engines

```sh
scripts/ecma-import/compare-keyorder.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --group own-keys
```

The [fixture](../../scripts/ecma-import/keyorder-cases.js) creates an
ordinary object with an inherited property, defines its own properties,
then replaces one with a non-enumerable accessor. In half the cases it
deletes the chosen key first. The getter throws if anything reads its
value. The result of `Reflect.ownKeys` records the original identity of
every key, including two symbols that share a description.

The [generator](../../scripts/ecma-import/keyorder_probes.py) covers
all 120 creation orders of each of two five-key sets, twice. Another
58 cases edit every position of four longer or shorter lists. One
list mixes all 19 keys, including a lone surrogate, U+0130 (whose
low byte is the digit zero), the empty string, `__proto__` and the
upper ends of both index ranges.

[`KeyProof::agrees`](../../examples/javascript/key_observation.hthr)
connects the observation to the internal methods on any valid history
with the indicated split, a configurable property and an extensible
object. The [certificate checker](../../examples/javascript/key_proof.hthr)
requires evidence for the category of every input key, a permutation
of the indices in ascending order, and the exact order of the other
two groups. The [boundary terms](../../examples/javascript/key_words.hthr)
use the model's decimal printer directly. The Python proposal and
the mapping of JavaScript literals to those terms can be inspected
separately.

QuickJS 2025-04-26, SpiderMonkey 128, Node 24 and 26, Chromium 156 and
Firefox 153.5.1 matched all 538 equations each. The four shells also
passed all 140 runs each for the 70 pinned Test262 files covering
`Reflect.ownKeys`, `Object.getOwnPropertyNames` and
`Object.getOwnPropertySymbols`. The separate `own-descriptors` group
covers 18 files for `Object.getOwnPropertyDescriptors` with 36 runs
per shell. All passed. These Test262 runs check the engines.

## Where do the descriptors go?

Try an object with a throwing getter, a non-enumerable property and a
symbol. The numeric key comes first even though we created it last.

```js
const token = Symbol()
const input = { get x() { throw new Error() }, [token]: 4 }
Object.defineProperty(input, "2", { value: 5 })
const output = Object.getOwnPropertyDescriptors(input)
Reflect.ownKeys(output)                   // ["2", "x", token]
Object.keys(output)                       // ["2", "x"]
output["2"].enumerable                    // false
output.x.get === Object.getOwnPropertyDescriptor(input, "x").get // true
```

The [public method](../../examples/javascript/all_descriptors.hthr)
obtains the keys once. For each key it asks for the current *descriptor*.
It never calls `Get` on the source. In this example `x` yields the getter
itself. The outer `"2"` property is enumerable, while the nested
`enumerable` field reports the original flag.

[`Dictionary::execute`](../../examples/javascript/dictionary_run.hthr)
proves normal completion for any ordinary source below the allocation
counter `n` in a heap with [space](../../examples/javascript/dictionary_space.hthr).
The heap tracks live keys without duplicates. Unallocated identities have
empty histories and property tables, are extensible, and are absent from
the allocation log. The proof allows any accessor hook. It uses the
generated lookup, ordinary definition and allocation rules throughout.

Let `keys` be the source's own key list before the call.
[The result lemmas](../../examples/javascript/dictionary_result.hthr)
give these observations.

* The outer object has identity `n`. Its key list equals `keys`.
  Its creation history records the traversal, so this conclusion also
  uses [idempotence of key ordering](../../examples/javascript/key_equivalence.hthr).
* At zero-based position `i`, the outer property is a writable,
  enumerable, configurable data property holding `Object(n + 1 + i)`.
  [`Image`](../../examples/javascript/dictionary_image.hthr) gives both
  the six possible fields and the answer at an arbitrary key. In
  particular, an explicitly undefined getter differs from a missing
  getter field.
* The counter advances by `1 + keys.length`. The log records
  `%Object.prototype%` for each allocation. Older objects keep their
  cells, key orders, prototype paths and extensibility. The store keeps
  prototype paths separate from the log. To read inherited properties
  the caller must reserve matching paths for these future identities.

The [single write proof](../../examples/javascript/dictionary_store.hthr)
justifies the final `! CreateDataPropertyOrThrow`. Every existing own
entry of the dictionary is a configurable data property. A key such as
`"__proto__"` creates an own property even in the presence of an inherited
setter.

For exotic sources the [step laws](../../examples/javascript/dictionary_visit.hthr)
use the actual state left by each lookup. A missing property skips both
allocation and installation. A throw preserves the prefix and the effects
of the failing lookup. [`opened` and `interrupted`](../../examples/javascript/dictionary_call.hthr)
connect those laws to the public call. Normal completion of arbitrary
proxy traps is outside the ordinary-source theorem.

```sh
scripts/ecma-import/translate.py --show Object.getOwnPropertyDescriptors
heather check --root examples/javascript examples/javascript/dictionary_result.hthr
scripts/ecma-import/shell_tests.py target/ecma/test262 --group own-descriptors
```

## Which writes survive?

An exception during `Object.defineProperties` can leave the target
partly updated. Even two TypeErrors at the same key can leave
different keys behind.

```js
function trial(badDescriptor) {
    const target = {}
    Object.defineProperty(target, "b", {value: 0})
    const descriptors = {
        a: {value: 1},
        get b() {
            target.seen = true
            return badDescriptor ? null : {value: 1}
        },
        c: {value: 1}
    }
    try {
        Object.defineProperties(target, descriptors)
    } catch (e) {
        if (!(e instanceof TypeError)) throw e
    }
    return Reflect.ownKeys(target)
}

trial(true)  // ["b", "seen"]
trial(false) // ["b", "seen", "a"]
```

Both runs begin with a non-writable, non-configurable `b`. Its
descriptor comes from a getter on the *other* object. The getter
writes `seen` in both runs. Returning `null` causes
`ToPropertyDescriptor` to throw before any collected record can
be applied. Returning an object lets the read pass finish. Now
`a` gets defined before the attempt to change `b` fails. The
method never writes `c`.

The [translated helper](../../examples/javascript/define_properties.hthr)
takes a single snapshot of the source keys. For each key, it checks
that the property still exists and is enumerable before reading
its value. A getter can add a property too late for this list or
remove one just in time to skip it. The internal methods for key
enumeration and lookup are parameters. For instance, a proxy could
throw during either operation.

* [`Eval::gather_order`](../../examples/javascript/batch_order.hthr)
  proves the recursive list builder agrees with appending each record
  to the end of a private list. The proof includes the state on error.
* [`Calls::read_failure`](../../examples/javascript/batch_apply.hthr)
  returns the exception and the exact state left by the failed read.
  It quantifies over the target's definition method.
* [`Calls::partial_definition`](../../examples/javascript/batch_partial.hthr)
  starts error allocation in the state left by the first refusal.
  A thrown exception instead propagates unchanged.
* [`Display::new_object`](../../examples/javascript/batch_create.hthr)
  checks the fresh, extensible, empty record and its prototype for
  `Object.create`. The parent may be null. Only `undefined` for the
  second argument skips the descriptor pass.

### What if we apply the same list twice?

[`Batch::public_result`](../../examples/javascript/batch_run.hthr)
relates the public call on an ordinary target to a traversal returning
the first rejected key, if any, and the heap before allocating an
error. Start from the state *after* the reads. If the key snapshot
has no duplicates, [`OwnMethods::separate`](../../examples/javascript/batch_keys.hthr)
proves that the resulting updates also have distinct keys. This
holds with arbitrary effects during collection.

Each definition can affect only the property at its key. So
[`Batch::predict`](../../examples/javascript/batch_frame.hthr)
can test every update against the same starting heap and take
the first rejection. [`Batch::twice`](../../examples/javascript/batch_again.hthr)
proves that replaying the collected list preserves every own
property, the extensibility map, the prototype information and
the remaining state. Both runs succeed or both stop at the same
key. This covers partial success. It says nothing yet about
running getters again or rebuilding the list from a changed object.

[`KeyLog::separate`](../../examples/javascript/key_snapshot.hthr)
derives distinct updates for an ordinary source directly from a valid
starting state. Even a getter that changes the next lookup cannot
duplicate a key in this snapshot. If the post-read state also has a
valid history, [`KeyLog::frozen`](../../examples/javascript/key_frozen.hthr)
proves that repeating the second pass preserves every object's
creation order as well. Definitions can only append keys. Once the
live cells are fixed, uniqueness rules out a longer history. The
comparison ends before any TypeError allocation.

The `define-properties` group in [the shell runner](../../scripts/ecma-import/shell_tests.py)
covers [632 definition files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/defineProperties)
and [320 creation files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/built-ins/Object/create).
SpiderMonkey 128 and Node 24 and 26 passed all 1,904 runs each.
QuickJS 2025-04-26 passed 1,902. Two require resizable buffers,
which this version lacks. These runs exercise the engines. Heather
checks the laws above separately.

## When can copying an object throw?

Consider the expression below for an ordinary object `x`.

```js
function copy(parent, x) {
  return Object.create(parent, Object.getOwnPropertyDescriptors(x))
}
```

With the usual `Object.prototype` it preserves own property descriptors
and their enumeration order. This is a shallow copy. For example, a
method keeps its identity. The result is extensible even if `x` is
frozen. Its prototype is `parent`, which can be `null`.

The two calls use *different* prototypes. The intermediate descriptors
inherit from `Object.prototype` regardless of `parent`. During the second
call `ToPropertyDescriptor` looks up fields on that chain. Here is a
counterexample in a fresh Node realm.

```js
const { runInNewContext } = require("node:vm")
const result = runInNewContext(`
  const x = Object.create(null)
  Object.defineProperty(x, Symbol(), { value: null })
  Object.defineProperty(Object.prototype, "get", { value: undefined })
  try {
    Object.create(null, Object.getOwnPropertyDescriptors(x))
    "returned"
  } catch (e) {
    if (!(e instanceof TypeError)) throw e
    "TypeError"
  }
`)
console.log(result) // "TypeError"
```

The descriptor for the symbol has its own `value` field and an
inherited `get`. Merely *having* both fields makes the descriptor
invalid. [`CloneExample::error`](../../examples/javascript/clone_example.hthr)
constructs this two-object heap and proves the result using the public
algorithms, including the state passed to the error allocator.

### The six inputs

Suppose the source has legal getters and setters. For every missing
field on a displayed descriptor, assume that looking up the field on
`Object.prototype` cannot invoke a getter. Absence, data properties of
any value and accessors without a getter all qualify. A field hidden
by an own property can have an arbitrary getter.

[`Clone::exact`](../../examples/javascript/clone_exact.hthr) proves that
the copy succeeds **if and only if neither row applies**.

| The source owns at least one | `Object.prototype` owns at least one of |
|---|---|
| Data property | `get`, `set` |
| Accessor property | `value`, `writable` |

[`Clone::criterion`](../../examples/javascript/clone_profile.hthr)
reduces the test for an arbitrary key list to these six presence bits.
A source with no own properties always succeeds. The other two descriptor
names, `enumerable` and `configurable`, are supplied by every complete
descriptor. A non-callable method can cause an earlier TypeError.
[The rejection proof](../../examples/javascript/stable_reject.hthr)
covers both that check and the final consistency check.

If the test passes, [`Clone::round_trip`](../../examples/javascript/clone_round_trip.hthr)
gives a [`Replica`](../../examples/javascript/clone_replica.hthr). It
specifies the allocation log, prototype path, attributes at *every* key,
order, and preservation of older objects. If the test fails,
[`Clone::fails`](../../examples/javascript/clone_refusal.hthr) gives the
state immediately before allocating the TypeError. The target already
exists but no definitions have run. Even a conflicting key at the end of
the list prevents every write.

[`Clone::Site`](../../examples/javascript/clone_site.hthr) requires
space for allocations, bounded old paths, a root `Object.prototype`,
a live source and an old or null target parent. The
[path reservation](../../examples/javascript/clone_paths.hthr) constructs
the paths needed for all intermediate objects and the result.
[`Clone::initial` and `Clone::put`](../../examples/javascript/clone_start.hthr)
build such sites. The model uses ordinary methods throughout, with
arbitrary callbacks and a separate error allocator. See also
[what a getter can change](#can-a-getter-change-the-kind) if the
assumption about inherited fields is dropped.

### Checking the six inputs

```sh
heather check --root examples/javascript examples/javascript/clone_example.hthr
scripts/ecma-import/compare-clone.py --engine node --replay
```

The [fixture](../../scripts/ecma-import/clone-cases.js) exercises all
64 profiles. For each it varies the inherited values (undefined, a
number, a function, or a setter-only property), the parent (null or
the source), and whether `enumerable` and `configurable` have throwing
getters. It restores the prototype in a `finally` block. The source is
non-extensible. Cases include hidden properties, two symbols with the
same description, `__proto__`, a shared object, NaN and negative zero.

The [driver](../../scripts/ecma-import/clone_probes.py) checks each
predicted outcome in Heather against the six-input function. The
fixture independently checks keys, allocation identities, flags, values
and unexpected calls. Its setup and observations are JavaScript tests.
The proof connects the criterion to both translated calls under the
stated assumptions.

QuickJS 2025-04-26, SpiderMonkey 128, Node 24 and 26, Chromium 156
and Firefox 153.5.1 each agreed on all 1,024 cases, with 400 copies
and 624 TypeErrors per engine.

## How long can a self-definition cycle be?

What changes if we call the method again instead of reusing the
list? Even a single enumerable property on the target can visit
arbitrarily many values before it repeats. All the objects in this
example are ordinary and every property is a plain data property.

```js
const k = Symbol()
const o = Object.create(null)
const nodes = Array.from({length: 4}, () => Object.create(null))
for (let i = 0; i < 4; ++i)
    nodes[i].value = nodes[i === 3 ? 1 : i + 1]
o[k] = nodes[0]

const seen = [nodes.indexOf(o[k])]
for (let i = 0; i < 7; ++i) {
    Object.defineProperties(o, o)
    seen.push(nodes.indexOf(o[k]))
}
seen // [0, 1, 2, 3, 1, 2, 3, 1]
```

The key `k` never changes. When the first pass gets `o[k]`, it
finds a node. As a descriptor, that node supplies just the field
`value`, which points to the *next* node. The second pass stores
that pointer at `k`. Omitting `enumerable` and `writable` from
the descriptor preserves their original `true` values. The next
call therefore takes the same step from the new node. A null
prototype keeps other descriptor fields out of the lookup.

[`Graph::realizes`](../../examples/javascript/self_step.hthr) proves
this behavior after any number of calls to the translated public
method. In a finite graph where each node has one outgoing edge,
the cursor follows that edge, every link survives and each call
returns the original target. The theorem leaves the host, allocator
and function bodies arbitrary. [The key lookup](../../examples/javascript/self_graph.hthr)
filters the two possible names by actual presence. `names` and
`links` check the result and rule out any unlisted property.

* [`Graph::same_at`](../../examples/javascript/self_cycle.hthr)
  equates a repeated cursor with repetition of the entire heap,
  comparing own properties pointwise.
* [`arbitrary_period`](../../examples/javascript/self_period.hthr)
  gives a heap for each initial length `t` and positive period
  `p`. The first `t + p` heaps, counting the initial one, are
  pairwise distinct. Thereafter the sequence repeats from `t`.
  In Heather the period is written as the successor of a natural.
* [`Graph::repeats` and `necessary`](../../examples/javascript/self_bound.hthr)
  use the pigeonhole principle. With `N` nodes a repeat must
  occur by call `N`. The construction uses exactly `t + p` nodes.
  That minimum applies to this graph representation. It is not
  a bound on all JavaScript programs.

Run `scripts/ecma-import/compare-selfdefine.py --engine node --replay`.
The [fixture](../../scripts/ecma-import/selfdefine-cases.js) compares
identities and data attributes, checking the other links, own keys,
prototypes and extensibility for each case. There are 440 observations
over all 32 graphs of sizes one through three and every starting node.
Another 90 cover longer paths through size 18. QuickJS 2025-04-26,
SpiderMonkey 128, Node 24 and 26, Chromium 156 and Firefox 153.5.1
agreed on all 530. The [equations](../../scripts/ecma-import/selfdefine_probes.py)
compare the public result and final cursor property. For longer paths
they use the first and second lap theorems, so replay need not unfold
every update. The general period proof is independent of these tests.

## Reviewing another edition

Run the following from the repository root.

```sh
scripts/ecma-import/translate.py --show ValidateAndApplyPropertyDescriptor
scripts/ecma-import/descriptor_editions.py
python3 scripts/ecma-import/test.py DescriptorTests
heather check --root examples/javascript examples/javascript/define_twice.hthr
```

The [edition reader](../../scripts/ecma-import/descriptor_editions.py)
compares three pinned excerpts offline. The [schema
reader](../../scripts/ecma-import/descriptor_schema.py) checks the
classification paragraph, permitted attributes, value domains and
defaults. The draft spells `[[Get]]` and `[[Set]]` as `[[Getter]]`
and `[[Setter]]`. It puts callability in the value domain, where the
release states it in the description. The default record in the
completion algorithm and the defaults used for new properties must
agree. [The 2025 classifiers](../../examples/javascript/descriptor_versions.hthr)
also accept an absent descriptor and return false in that case. Their
results on present records agree with the 2026 functions.

[The independent validation reader](../../scripts/ecma-import/define_tree.py)
checks the ESMeta conditions and generates another Heather definition.
Six steps remain prose in ESMeta. The reader checks both creation
instructions, the empty-descriptor test, both replacements and the
field loop at their exact positions. Matching these sentences is a
review boundary. The equivalence proofs compare the two translations
and cannot establish the meaning of the English by themselves.
