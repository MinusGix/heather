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
