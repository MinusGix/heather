"""Translate basic allocation and its ordinary callers.

Callers retaining the ordinary methods require both asserted slots.
The namespace branch of BasicLayout overrides all affected methods.
"""
import re

from realm_model import intrinsic_name
from references import Reader
from source import PARAMETER
from structured import require


def basic(r):
    names = r.names["_internalSlotsList_"]
    r.expect(f"Set {names} to the list-concatenation of {names} and « [[PrivateElements]] ».")
    obj = r.bind(f"a newly created object with an internal slot for each name in {names}")
    r.expect('NOTE: As described in <emu-xref href="#sec-object-internal-methods-and-internal-slots" title></emu-xref>, '
             'the initial value of each such internal slot is *undefined* unless specified otherwise.')
    r.expect(f"Set {obj}.[[PrivateElements]] to a new empty List.")
    r.expect(f"Set {obj}'s essential internal methods to the default ordinary object definitions specified in "
             '<emu-xref href="#sec-ordinary-object-internal-methods-and-internal-slots"></emu-xref>.')
    r.expect(f"Assert: If the caller will not be overriding both {obj}'s [[GetPrototypeOf]] and [[SetPrototypeOf]] "
             f"essential internal methods, then {names} contains [[Prototype]].")
    r.expect(f"Assert: If the caller will not be overriding all of {obj}'s [[SetPrototypeOf]], [[IsExtensible]], "
             f"and [[PreventExtensions]] essential internal methods, then {names} contains [[Extensible]].")
    prefix = f"If {names} contains [[Extensible]], set {obj}.[[Extensible]] to "
    flag, = r.match(re.escape(prefix) + r"\*(true|false)\*\.")
    r.expect(f"Return {obj}.")
    return f"""fn BasicLayout::allocate(layout: BasicLayout) → NewOrdinary {{
    let names := layout.slots() ++ [PrivateElementsName];
    let obj := NewOrdinary::mk(names, λ _ => Data(Undefined));
    let empty := obj.set(PrivateElementsName, Privates([]));
    if ExtensibleName.present(names) {{
        empty.set(ExtensibleName, Data(Boolean({flag})))
    }} else {{
        empty
    }}
}}

fn OrdinaryLayout::make_basic_object(layout: OrdinaryLayout) → NewOrdinary {{
    BasicLayout::allocate(KeepOrdinary(layout))
}}"""


def ordinary(r):
    proto, more = r.names["_proto_"], r.names["_additionalInternalSlotsList_"]
    slots, first, second = r.match(rf"Let ({PARAMETER.pattern}) be « \[\[(\w+)\]\], \[\[(\w+)\]\] »\.")
    require(slots not in r.bound and {first, second} == {"Prototype", "Extensible"}, "expected ordinary slots")
    r.bound.add(slots)
    r.expect(f"If {more} is present, set {slots} to the list-concatenation of {slots} and {more}.")
    obj = r.bind(f"MakeBasicObject({slots})")
    r.expect(f"Set {obj}.[[Prototype]] to {proto}.")
    r.expect(f"Return {obj}.")
    # The fresh object cannot escape before the prototype write. Publish
    # it with both slots initialized, consuming exactly one identity.
    return f"""fn CreationHeap::ordinary_object_create<X>(
    proto: Option<ℕ>,
    additional: Option<List<SlotName>>,
) → Eval<CreationHeap<X>, ℕ> {{
    let extra := match additional {{
        None => [],
        Some(names) => names,
    }};
    let layout := OrdinaryLayout::mk([{first}Name, {second}Name, ..extra], by decide, by decide);
    let obj := layout.make_basic_object();
    let parent := match proto {{
        None => Null,
        Some(id) => Object(id),
    }};
    CreationHeap::publish(obj.set(PrototypeName, Data(parent)))
}}"""


def from_constructor(r):
    ctor, default = r.names["_constructor_"], r.names["_intrinsicDefaultProto_"]
    names = r.names["_internalSlotsList_"]
    r.expect(intrinsic_name(default))
    proto = r.bind(f"? GetPrototypeFromConstructor({ctor}, {default})")
    slots, = r.match(rf"If {names} is present, let ({PARAMETER.pattern}) be {names}\.")
    require(slots not in r.bound, "reused binding for slot names")
    r.expect(f"Else, let {slots} be a new empty List.")
    r.expect(f"Return OrdinaryObjectCreate({proto}, {slots}).")
    return """fn Realms::ordinary_create_with<S>(
    realms: Realms<S>,
    ops: PropertyOps<S>,
    ctor: ℕ,
    default: IntrinsicProto,
    names: Option<List<SlotName>>,
    allocate: Option<ℕ> → Option<List<SlotName>> → Eval<S, ℕ>,
) → Eval<S, ℕ> {
    let proto <- realms.get_prototype_from_constructor(ops, ctor, default);
    let slots := match names {
        Some(xs) => xs,
        None => [],
    };
    allocate(Some(proto), Some(slots))
}

fn Realms::ordinary_create_from_constructor<X>(
    realms: Realms<CreationHeap<X>>,
    ops: PropertyOps<CreationHeap<X>>,
    ctor: ℕ,
    default: IntrinsicProto,
    names: Option<List<SlotName>>,
) → Eval<CreationHeap<X>, ℕ> {
    realms.ordinary_create_with(ops, ctor, default, names, CreationHeap::ordinary_object_create)
}"""


def operation(rule):
    r = Reader(rule)
    result = {"MakeBasicObject": basic, "OrdinaryObjectCreate": ordinary,
              "OrdinaryCreateFromConstructor": from_constructor}[rule.name](r)
    r.finish()
    return result
