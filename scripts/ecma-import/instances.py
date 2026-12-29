"""Lower per-instance construction. Keep each initializer in the loop body."""
import re

from private_ops import refusal
from references import Reader
from source import PARAMETER


def create(r):
    args = ", ".join(r.names[name] for name in ("_O_", "_P_", "_V_"))
    success = r.bind(f"? CreateDataProperty({args})")
    error = refusal(r, f"{success} is *false*")
    return f"""fn Ordinary::create_or_throw<S>(
    objects: Ordinary<S>,
    ops: PropertyOps<S>,
    obj: ℕ,
    key: PropertyKey,
    value: Value,
) → Eval<S, Unit> {{
    let success <- objects.create_data_property(obj, key, value);
    if success {{ Eval::pure(()) }} else {{ ops.error({error}) }}
}}"""


def define(r, *, owner="ClassRuntime", runtime="rt", install="rt.host.field_add(rt.vm.ops, obj, key, value)"):
    obj, record = r.names["_receiver_"], r.names["_fieldRecord_"]
    name = r.bind(f"{record}.[[Name]]")
    init = r.bind(f"{record}.[[Initializer]]")
    r.expect(f"If {init} is not ~empty~, then")
    value = r.bind(f"? Call({init}, {obj})", 1)
    r.expect("Else,")
    r.expect(f"Let {value} be *undefined*.", 1)
    r.expect(f"If {name} is a Private Name, then")
    r.expect(f"Perform ? PrivateFieldAdd({obj}, {name}, {value}).", 1)
    r.expect("Else,")
    r.expect(f"Assert: {name} is a property key.", 1)
    r.expect(f"Perform ? CreateDataPropertyOrThrow({obj}, {name}, {value}).", 1)
    return f"""fn {owner}::define_field<X>(rt: {owner}<X>, obj: ℕ, field: ClassField) → Eval<PrivateHeap<X>, Unit> {{
    let value <- match field.initializer {{
        Some(id) => {runtime}.vm.call(Object(id), Object(obj), None),
        None => Eval::pure(Undefined),
    }};
    match field.name {{
        PrivateKey(key) => {install},
        PublicKey(key) => {runtime}.objects.create_or_throw({runtime}.vm.ops, obj, key, value),
    }}
}}"""


def initialize(r, *, owner="ClassRuntime", member="rt.host.member_add(rt.vm.ops, obj, m.key, m.member)", gate=None):
    obj, ctor = r.names["_O_"], r.names["_constructor_"]
    # The slots are immutable during initialization. Refuse changed
    # element kinds, a swapped argument, a reverse loop or a missing ?.
    loops = []
    checks = ""
    for slot, kind, op, field, step in (
        ("PrivateMethods", "PrivateElement", "PrivateMethodOrAccessorAdd", "methods",
         "λ m => " + member),
        ("Fields", "element", "DefineField", "fields", "rt.define_field(obj)"),
    ):
        projection = f"{ctor}.[[{slot}]]"
        if r.index < len(r.lines) and r.lines[r.index].endswith(f" be the value of {projection}."):
            projection = "the value of " + projection
        items = r.bind(projection)
        if field == "methods" and gate:
            checks = gate(r, obj, items) + "\n    "
        item, = r.match(rf"For each {kind} ({PARAMETER.pattern}) of {re.escape(items)}, do")
        if item in r.bound:
            raise ValueError(f"step {r.index}: duplicate loop binding {item}")
        r.expect(f"Perform ? {op}({obj}, {item}).", 1)
        loops.append(f"Eval::for_each(ctor.{field}, {step})")
    return f"""fn {owner}::initialize<X>(rt: {owner}<X>, obj: ℕ, ctor: ClassElements) → Eval<PrivateHeap<X>, Unit> {{
    {checks}<- {loops[0]};
    {loops[1]}
}}"""


def instance_operation(rule):
    reader = Reader(rule)
    emit = {"CreateDataPropertyOrThrow": create, "DefineField": define, "InitializeInstanceElements": initialize}
    code = emit[rule.name](reader)
    reader.expect("Return ~unused~.")
    reader.finish()
    return code
