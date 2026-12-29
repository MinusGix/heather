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
