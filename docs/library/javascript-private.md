# When does a private field have to exist?

A simple assignment can succeed on an object which lacks the field when
the expression starts. The right operand can install it. A logical
assignment to the same missing field stops at the read.

```js
class Base { constructor(obj) { return obj; } }
class Stamp extends Base {
  #x = 1;
  static simple(obj) { return obj.#x = (new Stamp(obj), 2); }
  static logical(obj) { return obj.#x ??= (new Stamp(obj), 2); }
  static has(obj) { return #x in obj; }
  static read(obj) { return obj.#x; }
}
const a = Object.freeze({}), b = Object.freeze({});
Stamp.simple(a)         // 2
Stamp.read(a)           // 2
try { Stamp.logical(b); } catch (err) { console.log(err instanceof TypeError); }  // true
Stamp.has(b)            // false
```

The superclass constructor returns the object we passed in. Initialization
of the derived field takes place on that object. Freezing it has no effect
on private elements. The two assignments take these paths.

| Expression | First access to `#x` | Result when the field starts out absent |
|---|---|---|
| `obj.#x = rhs()` | After `rhs()`, in `PutValue` | The write succeeds if the right side installs a field and returns normally |
| `obj.#x ??= rhs()` | Before `rhs()`, in `GetValue` | A new TypeError, even if the right side could install the field |

The [assignment proofs](../../examples/javascript/private_assignment.hthr)
start with a resolved private name and an object identity. They use the
translated `GetValue`, `PutValue`, assignment operators, `PrivateGet` and
`PrivateSet`. They quantify over the heap, possible public operations,
callbacks and error allocator. `Calls::stamp` models the field installation
and result of the example's right operand. It invokes the actual
`PrivateFieldAdd` translation. The [initialization proofs](../../examples/javascript/instance_laws.hthr)
also derive the effect of the right operand from the constructor's lists
of fields and methods. The caller still supplies the object returned by
the superclass, the lists themselves and the initializer body.

- `PrivateMethods::simple` and `logical` give the complete schedules,
  including all state changes and throws. A property name never supplies
  an inferred name for a function on the right.
- `Calls::install_during_assignment` proves the first row for arbitrary
  initial and replacement values on any object allowed by the host.
- `Calls::missing_before_rhs` proves the second for **every** right operand
  and all three logical assignment operators. It includes the state
  reached by the allocator of the error object.
- `Calls::keep_method` shows how logical assignment can succeed even
  though the target is a read-only method. It returns the method and
  leaves the entire heap unchanged when the branch keeps the old value.

## What survives a failed constructor?

```js
class Mixed extends Base {
  #x;
  y;
  static has(obj) { return #x in obj; }
}
const sealed = Object.preventExtensions({});
try { new Mixed(sealed); } catch (err) { console.log(err instanceof TypeError); } // true
Mixed.has(sealed)        // true
Object.hasOwn(sealed, "y") // false
```

The constructor failed, yet `sealed` gained a private field. Reversing the
field declarations would leave the object unbranded. A second attempt
in the original order fails on the duplicate before trying to add `y`.

The [class rules](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L6799-L6843)
first install the private methods and accessors. They then process the
public and private fields together, in order. The [reader](../../scripts/ecma-import/instances.py)
checks the two forward loops and the call with an omitted argument list.
The source excerpt includes the field record table and the table of
ECMAScript function slots. Their types constrain the list elements,
field names and optional initializer. The [model](../../examples/javascript/class_data.hthr)
accepts just the two constructor lists. It does not yet derive them from
a class declaration or run a general constructor body.

```sh
scripts/ecma-import/translate.py --show InitializeInstanceElements
scripts/ecma-import/translate.py --show DefineField
target/release/heather check examples/javascript/instance_laws.hthr
```

- `Eval::for_each_append` proves by induction that a loop can be split
  after any prefix. A throw keeps all effects through the failing step.
- `duplicate_method` permits any successful prefix of methods. A duplicate
  at the next step prevents every field initializer from running.
- `duplicate_field` checks for a duplicate **after** the initializer runs.
  Even a reentrant installation during the initializer counts. If the
  initializer itself throws, `initializer_throws` preserves that exact
  throw and state, for either kind of field.
- `partial_install` gives the exact heap passed to the TypeError allocator
  in the example. It assumes an absent public property on a non-extensible
  ordinary object and an allowed, absent private name. As elsewhere,
  claims about the heap after allocation require an allocator that
  preserves the relevant entries.
- `initialize_during_assignment` extends the opening example to any
  normally returning initializer. It invokes the callable on the receiver
  with zero arguments and installs the field in the resulting heap.
  If that name is fresh there and the host allows it, the simple assignment
  writes its replacement value and returns it.

## How does a spelling become a key?

```js
class Outer {
  #x = 1;
  static has(obj) { return #x in obj; }
  static Inner = class {
    #x = 2;
    static has(obj) { return #x in obj; }
  };
}
const obj = new Outer();
Outer.has(obj)        // true
Outer.Inner.has(obj)  // false
```

[ResolvePrivateIdentifier](../../examples/javascript/private_lookup.hthr)
searches each frame in order, comparing the private names' descriptions
to the identifier's StringValue. It returns the first match in the
nearest matching frame. A [private identifier](../../examples/javascript/private_scope.hthr)
supplies this spelling and a function from states to frames. The proof
that a declaration is visible in each state stands for the static check
on private names. The importer never inserts a default key.

[`PrivateName::nonempty` and `outer_exists`](../../examples/javascript/property_laws.hthr)
discharge the non-null assertions at the initial lookup and on each
recursive call. `extend` proves that a match in any prefix of the chain
shadows everything outside it. `same_text_different_brand` proves the
two results above on one heap for arbitrary spelling, distinct serials
and any initial field value. `setter_only` shows that even a positive
test does not guarantee a successful read. A private setter without
a getter counts as present.

[Member and call access](../../examples/javascript/property_access.hthr)
both evaluate and read the base first. `after_base` captures the scope
then in force. `logical_at` and `simple_at` keep that key for the write
even if the getter or right operand changes the state. For a computed
public property, `Target::member_agrees` connects the translated access
to the target used in the [assignment proofs](javascript-assignments.md).

Public `in` reads **both operands** before testing for an object on the
right. `Calls::in_after` proves the ordering. If the right side is a
primitive, a TypeError takes precedence over any conversion of the key.
For `#x in obj`, the right operand is the only evaluated expression.
`has_after` uses its final state for both lookup and membership.

To compare with the [pinned Test262 files](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/in)
in a local checkout, run

```sh
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --group in --engine node
```

All four [tested shells](javascript-assignments.md) passed 69 runs over
36 files. The async test uses the pinned `doneprintHandle.js`. A process
that exits without a completion message fails. Parse errors and `await`
in this group exercise the engines beyond the formalized fragment.

## What identifies the field?

The [ECMA-262 operations](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L6675-L6779)
operate on each object's list of private elements. Try

```sh
scripts/ecma-import/translate.py --show PrivateGet
scripts/ecma-import/translate.py --uses PrivateElementFind
target/release/heather check examples/javascript/private_assignment.hthr
```

[The representation](../../examples/javascript/private_data.hthr) pairs
a description with a serial number. Two declarations with the spelling
`#x` can have different keys. A caller assigning serials must give distinct
names to distinct declarations and share a name between a paired getter
and setter. The private list lives in the same heap as ordinary own
properties, prototypes, extensibility and client state. Only the exact
object and key participate in a lookup. A proxy and its target can have
completely different private elements.

[The importer](../../scripts/ecma-import/private_ops.py) checks the
PrivateElement field table for the selected edition. Only a field has
a writable value. A method has a readable value. An accessor has two
optional function identities. The latter two are the only inputs to
`PrivateMethodOrAccessorAdd`. The translator checks the accessor slot
names, receiver and argument list before generating
[these operations](../../examples/javascript/private_elements.hthr).

The [heap proofs](../../examples/javascript/private_laws.hthr) use
structural induction over the list. `fresh` and `duplicate` cover both
ways of adding an element. A duplicate fails even if its kind differs
from the first. `read_after_private_write` proves that writing a field and
then reading it yields the new value. The state equation changes only
the field on this object, regardless of extensibility. `independent` and
`other` isolate changes to other names and other objects. The lookup
returns the first match even on a malformed initial list. Installation
rejects an existing key and never creates such a duplicate.

`get_accessor` and `put_accessor` reduce access to the generated `Call`.
The getter receives the original object and no arguments. The setter
receives that object and exactly one argument. A normal return value is
discarded. A throw, including all effects up to the throw, propagates.
The caller still supplies the function bodies and the allocation policy.

## Which receivers can the browser reject?

ECMA-262 requires an unchanged kind of completion on repeated calls to
`HostEnsureCanAddPrivateElement` with the same object. The
[HTML algorithm](https://github.com/whatwg/html/blob/dfb63a41172a0a91253f9165cf6db69cd6a396ca/source#L123666-L123678)
throws a TypeError for a WindowProxy or an object implementing Location.
Otherwise it returns normally. Both additions run the hook before the
duplicate check. Non-browser hosts skip it.

The [web importer](javascript-web.md#reproduce-the-import) checks both
standards and generates [the hook](../../examples/javascript/private_host.hthr).
Its only browser input is a classification of object identities. For a
fixed classification, `PrivateHost::stable` proves agreement across arbitrary
states and allocators, even of different types. The agreement concerns
the kind of completion. Freshly allocated exception objects can differ.
`PrivateHost::blocked` gives the exact result and state of a refusal.
These results are independent of the Web IDL interpretation used for
public writes to `document.all`.

## What do actual classes do?

The [JavaScript fixture](../../scripts/ecma-import/private-cases.js) makes
a fresh pair of classes for each case. A base class returns an object
chosen by the test. The inner and outer classes both declare `#x`. The
program reports the result or exception, ordered calls, getter and
setter arguments, and whether each receiver is the stamped object, the
other object, or neither. A follow-up check tests the inner name on
both objects, the outer name, the presence of a separate method and
any public field. It reads data fields only, so inspecting the outcome
does not trigger accessors.

The [Heather program](../../examples/javascript/private_observations.hthr)
instantiates the operations above. It models the constructor lists and
returned receivers directly. The fixture has just two kinds of throw,
an escaping TypeError and the literal `null`. The observation records
the TypeError as a fresh object, without comparing messages or stacks.
Each [prediction](../../scripts/ecma-import/private_probes.py) needs an
equality proof, and each distinct alternative needs an inequality proof.
For example, if a setter ran with the wrong receiver but returned
normally, a check of just the expression result would miss the difference.

From the repository root after a release build, select one or more
executables. The browser options require Puppeteer as in the
[web comparison](javascript-web.md). The extra browsers run offline,
each case in a fresh same-origin blank frame.

```sh
scripts/ecma-import/compare-private.py --engine node --engine qjs --engine js128 \
  --chromium /path/to/chromium --firefox /path/to/firefox \
  --test262 target/ecma/test262 --replay
```

Omit the browser flags for a shell-only run. Omit `--test262` to use
just the generated cases. The command exits unsuccessfully for any
disagreement, **including a proved difference**. Inspect
`target/ecma/private_members.hthr` and `target/ecma/private_browser.hthr`
for the equations, and the corresponding `.k1` files for replay.

| Engine | Common inputs | Extra browser inputs |
|---|---:|---:|
| QuickJS 2025-04-26 | 348/369 | — |
| SpiderMonkey 128.14.0 | 359/369 | — |
| Node 24.22.3 and 26.15.1 | 369/369 each | — |
| Chromium 156.0.8078.79 | 369/369 | 63/85 |
| Firefox 153.5.1 | 369/369 | 85/85 |

Two small programs isolate all 31 common-case differences.

```js
class WriteOnly {
  set #x(v) {}
  has() { return #x in this; }
}
new WriteOnly().has()  // true in the model, false in this QuickJS

let seen;
class Base { constructor(obj) { return obj; } }
class Access extends Base {
  set #x(v) { seen = this; }
  static write(obj) { obj.#x = true; }
}
const target = {}, proxy = new Proxy(target, {});
new Access(proxy);
Access.write(proxy);
seen === proxy   // true in the model, false in this SpiderMonkey
```

The 21 QuickJS differences all involve a setter without a getter. The
setter can run even when the membership test says the name is absent.
The ten SpiderMonkey differences involve private setters on live or
revoked proxies. The observed receiver differed from **both** the proxy
and its target. The getter saw the proxy. Firefox 153 did not exhibit
that difference.

The extra cases use `window`, `location`, `document`, `document.all`,
a fresh element and proxies wrapping those objects. All 22 Chromium
differences involved installing a private element directly on the
WindowProxy or Location. Four were setup steps on the target before a
subsequent read on a proxy. Adding the element to the proxy itself is
allowed. The [corresponding Web Platform Test](https://github.com/web-platform-tests/wpt/blob/1b88335324d5ad719f34f70a9972e6d17163f94e/js/behaviours/HostEnsureCanAddPrivateElement.window.js)
also expects refusal. These local observations exercise only same-origin
objects in their original documents. They do not run the WPT navigation
tests.

With `--test262`, the four shells also passed the 69 membership runs
and 89 runs over 45 [class element tests](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/statements/class/elements).
Their accessor membership examples use getters. The selected proxy
getter test checks its return value and public traps. The two small
programs above ask different questions.

Two additional tests at that same pin carry the
[`nonextensible-applies-to-private` feature flag](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/features.txt#L64-L66).
They expect the [Stage 3 proposal](https://github.com/tc39/proposal-nonextensible-applies-to-private/blob/a10e22e8b80dd3d3fe9e78ef228a44dd51400444/spec.emu)
and run separately. All four shells allowed installation where those
tests expected a TypeError, so each passed 0/2.

```sh
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group nonextensible
```

## When does a proxy have to tell the truth?

A trap for `isExtensible` can change the correct answer before returning
it. Here the target starts out extensible. The trap reports false,
and the operation succeeds.

```js
const target = {};
const proxy = new Proxy(target, {
  isExtensible(obj) {
    Object.preventExtensions(obj);
    return false;
  },
});
Object.isExtensible(proxy)  // false
```

[`ProxyLink::answer`](../../examples/javascript/proxy_laws.hthr) proves
a stronger property. For **every** successful proxy query, running the
target operation from the state left by the handler returns the same
Boolean **and the same final state**. The target itself can be another
proxy. Its effects occur after the handler. If the target throws, its
exception wins. If it returns a different Boolean, the caller creates
a TypeError in the resulting state.

The [source](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L15615-L15634)
validates the proxy and immediately copies both slots. A
[`ProxyStatus`](../../examples/javascript/proxy_data.hthr) has both slots
or neither. The [translation](../../examples/javascript/extensibility.hthr)
retains the validated pair as evidence for the caller. Forgetting the
pair gives the specified unused result of `ValidateNonRevokedProxy`.
The getter for the trap and the trap itself can revoke the proxy, yet
the current invocation keeps using the saved target. A new invocation
reads the current status. `Extensibility::with_proxy` composes a finite
stack of such layers over a caller-supplied dispatch operation.

`Object.isExtensible` and `Reflect.isExtensible` agree on objects.
On primitives the former returns false and the latter throws. The
[importer](../../scripts/ecma-import/extensibility.py) checks both calls,
including which one invokes the internal method directly.

```sh
scripts/ecma-import/translate.py --show 'ProxyExoticObject.[[IsExtensible]]'
target/release/heather check examples/javascript/proxy_laws.hthr
python3 scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group extensible
```

The three pinned Test262 directories contain 58 files. SpiderMonkey and
both Node versions passed all 116 runs. One test creates the proxy in a
separate realm and checks which TypeError constructor supplies the
exception. The runner verifies that the other realm has distinct
intrinsics. QuickJS's standard shell passed 114 and reported the other
two as unsupported. With the [QuickJS realm host](javascript-design.md#testing-across-realms)
it passed all 116.
The Heather model leaves realm-specific allocation to the caller.

## What would change under the Stage 3 proposal?

A field can close its own receiver before the engine installs the field.
Run this as a script or in a fresh console.

```js
class Close {
  #x = Object.preventExtensions(this)
  static has(o) { return #x in o }
}
Close.has(new Close())
```

The 2026 algorithm returns `true`. The [proposed instance
rules](../../examples/javascript/nonextensible.hthr) throw a `TypeError`
in `new Close()`. Both perform the initializer. Only the proposed rule
queries extensibility between that call and the lookup of the name.

The [importer](../../scripts/ecma-import/nonextensible.py) reads the
[original ecmarkup edits](../../examples/javascript/nonextensible.emu).
It projects each edited algorithm twice. Keeping the deletions must
recover the pinned ECMA-262 body, allowing the formal parameters to be
renamed by position. Keeping the insertions supplies the new body. The
same readers check the calls, propagation markers and step order in both
versions. We translate the unchanged `DefineField` again to bind its
call to the new `PrivateFieldAdd`. Two additional edits assert and explain
freshness during static initialization. The importer checks their text
and reports that `ClassDefinitionEvaluation` is outside the model.

```sh
scripts/ecma-import/nonextensible.py --edits
target/release/heather check examples/javascript/proposal_laws.hthr
```

The report pairs each generated definition with the lines changed in
`nonextensible.emu`. A minus sign uses the old step path, a plus sign
the proposed one. [Corrections](javascript-design.md#correcting-a-rule-without-forking-the-model)
in `PROPOSAL_CORRECTIONS` match **after** projection. For instance, the
field check is step `(2,)` and the method check is `(2, 2)`. The checked-in
list is empty. Regenerate with `--write`.

[Three results](../../examples/javascript/proposal_laws.hthr) help
separate the impact of the proposal from existing errors.

* `after_initializer_iff` gives the exact condition for disagreement on
  a private field after a successful initializer on an ordinary object.
  The receiver must be non-extensible, the host must permit the addition
  and the name must still be absent. Otherwise the outcomes agree down
  to the heap and exception allocation. A throwing initializer agrees
  unconditionally.
* `begin_batch` and `batch` let one successful host and extensibility
  check cover a nonempty list of private methods and accessors. The list
  starts in the state left by the query. An empty list skips that check.
  Public fields use the same `CreateDataPropertyOrThrow` as before.
* `initialize_success` proves that every successful proposed
  initialization on an **ordinary** receiver succeeds under the
  released rules with exactly the same final heap. It covers arbitrary
  method and field lists and effectful initializers. The two runs use
  the same supplied callbacks. A proxy can run user code during an extra
  check, so this last claim needs the ordinary receiver restriction.

### Can both constructors succeed and leave different heaps?

Yes, if the receiver is a proxy. This example revokes the proxy in the
getter for the trap. Reading the property succeeds and the current
invocation still has its original target.

```js
const pair = Proxy.revocable({}, {
  get isExtensible() {
    pair.revoke()
    return Reflect.isExtensible
  }
})
class Give { constructor() { return pair.proxy } }
class Stamp extends Give {
  #m() {}
  get #g() {}
}
new Stamp()
```

In the released model no query runs and the proxy stays live. Under the
proposal the method and the getter share a single query. Both are
installed, and the proxy ends up revoked. Add a private field and the
second check sees the revocation, **after** the initializer runs.
[`revoked_on_return`, `still_live` and `revoked_between_checks`](../../examples/javascript/proposal_observations.hthr)
prove these outcomes for a handler that logs the same lookup and calls.

```sh
scripts/ecma-import/compare-stage.py --engine node --replay
```

The [257 programs](../../scripts/ecma-import/stage-cases.js) execute
unchanged on each engine. They include direct calls to
`Object.isExtensible` and `Reflect.isExtensible` as controls. The handler
can report the wrong answer, throw, close the target or revoke its
proxy. A second stamp uses the very same identity and names. We observe
the return or throw, the order and arguments of calls, the target's final
extensibility, revocation and which names remain on the receiver.

| Agreement on the same 257 inputs | Per engine |
| --- | ---: |
| Both sets of rules | 89 |
| Only the 2026 rules | 168 |
| Only the proposal | 0 |
| Neither | 0 |

QuickJS, SpiderMonkey 128, Node 24 and 26, Chromium 156 and Firefox 153
gave the same counts. Pass `--chromium` and `--firefox` with the paths
to their executables using the [browser setup](javascript-web.md).
A result matching neither model makes the command fail.

The [predictor](../../scripts/ecma-import/stage_probes.py) supplies
candidate traces for both models. Heather checks all 514 equations in
`target/ecma/stages.hthr`, even when no engine implements an outcome.
For each of the 168 distinct outcomes on either side it also checks an
inequality against the other side. Longer executions use a checkpoint
after each successful batch or field. The proof verifies the entire
intermediate heap, including the private element list, before using it.
The mapping of engine data to these observations is still external.
