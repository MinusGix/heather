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
`PrivateFieldAdd` translation. Deriving that action from class syntax and
constructor evaluation is still work to do.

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
