"""Lower private-element operations over the per-object list.

The containing object and key identify the cell throughout a lookup. A
field update can only touch the cell just found. An accessor call goes
through the normal Call operation with the lookup object as its receiver.
"""
import re

from references import Reader
from source import PARAMETER

ERROR = r"a \*(TypeError|ReferenceError|RangeError)\* exception\."


def refusal(reader, condition, depth=0):
    error, = reader.match(re.escape(f"If {condition}, throw ") + ERROR, depth)
    return error


def find(reader, obj):
    key = reader.names["_P_"]
    bound, test = reader.match(re.escape(f"If {obj}.[[PrivateElements]] contains a PrivateElement ")
                               + rf"({PARAMETER.pattern}) such that ({PARAMETER.pattern})"
                               + re.escape(f".[[Key]] is {key}, then"))
    if bound != test or bound in reader.bound:
        raise ValueError("expected a fresh element tested by its own key")
    reader.expect(f"Return {bound}.", 1)
    reader.expect("Return ~empty~.")
    return """fn PrivateElement::find(entries: List<PrivateElement>, key: PrivateName) → Option<PrivateElement> {
    match entries {
        [] => None,
        [head, .._] with (rest) => if head.key == key { Some(head) } else { rest },
    }
}"""


def browser_gate(reader, obj, depth=0):
    reader.expect("If the host is a web browser, then", depth)
    reader.expect(f"Perform ? HostEnsureCanAddPrivateElement({obj}).", depth + 1)


def released_gate(reader, obj, field):
    browser_gate(reader, obj)
    return ("PrivateHost", "host: PrivateHost,\n    ops: PropertyOps<PrivateHeap<X>>",
            "<- host.ensure(ops, obj);")


def add(reader, obj, field, *, gate=released_gate):
    if field:
        op, key, params = "field_add", reader.names["_P_"], "value: Value"
        append = ("PrivateElement { [[Key]]: " + key + ", [[Kind]]: ~field~, [[Value]]: "
                  + reader.names["_value_"] + " }")
        item = "PrivateField(value)"
    else:
        method = reader.names["_method_"]
        reader.expect(f"Assert: {method}.[[Kind]] is either ~method~ or ~accessor~.")
        op, key, params = "member_add", method + ".[[Key]]", "member: PrivateMember"
        append, item = method, "Behavior(member)"
    owner, context, checks = gate(reader, obj, field)
    entry = reader.bind(f"PrivateElementFind({obj}, {key})")
    error = refusal(reader, f"{entry} is not ~empty~")
    reader.expect(f"Append {append} to {obj}.[[PrivateElements]].")
    reader.expect("Return ~unused~.")
    args = (context, "obj: ℕ", "key: PrivateName", params)
    header = f"fn {owner}::{op}<X>("
    suffix = ") → Eval<PrivateHeap<X>, Unit> {"
    compact = ", ".join(args)
    if "\n" in compact or len(header + compact + suffix) > 120:
        compact = "\n    " + ",\n    ".join(args) + ",\n"
    return f"""{header}{compact}{suffix}
    {checks}
    let entries <- PrivateHeap::read(obj);
    match PrivateElement::find(entries, key) {{
        Some(_) => ops.error({error}),
        None => PrivateHeap::write(obj, entries ++ [PrivateElement::mk(key, {item})]),
    }}
}}"""


def accessor(reader, entry, obj, slot, *, write):
    depth = int(write)
    reader.expect(f"Assert: {entry}.[[Kind]] is ~accessor~.", depth)
    condition = f"If {entry}.[[{slot}]] is *undefined*, throw "
    error, = reader.match(re.escape(condition) + ERROR, depth)
    method = reader.bind(f"{entry}.[[{slot}]]", depth)
    if write:
        value = reader.names["_value_"]
        reader.expect(f"Perform ? Call({method}, {obj}, « {value} »).", depth)
        call = "vm.call(Object(id), Object(obj), Some([value])).map(λ _ => ())"
    else:
        reader.expect(f"Return ? Call({method}, {obj}).")
        call = "vm.call(Object(id), Object(obj), None)"
    return error, call


def get(reader, entry, obj, missing, slot):
    reader.expect(f"If {entry}.[[Kind]] is either ~field~ or ~method~, then")
    reader.expect(f"Return {entry}.[[Value]].", 1)
    error, call = accessor(reader, entry, obj, slot, write=False)
    return f"""fn Calls::private_get<X>(vm: Calls<PrivateHeap<X>>, obj: ℕ, key: PrivateName) → Eval<PrivateHeap<X>, Value> {{
    let entries <- PrivateHeap::read(obj);
    match PrivateElement::find(entries, key) {{
        None => vm.ops.error({missing}),
        Some(entry) => match entry.item {{
            PrivateField(value) => Eval::pure(value),
            Behavior(PrivateMethod(value)) => Eval::pure(value),
            Behavior(PrivateAccessor(None, _)) => vm.ops.error({error}),
            Behavior(PrivateAccessor(Some(id), _)) => {call},
        }},
    }}
}}"""


def put(reader, entry, obj, missing, slot):
    # The 2025 edition tests for a method only after ruling out a field.
    # The two tags are disjoint and the test has no observable effects.
    field = f"If {entry}.[[Kind]] is ~field~, then"
    method = f"{entry}.[[Kind]] is ~method~"
    earlier = reader.lines[reader.index:reader.index + 1] == ("1. " + field,)
    if not earlier:
        readonly = refusal(reader, method)
    reader.expect(field)
    reader.expect(f"Set {entry}.[[Value]] to {reader.names['_value_']}.", 1)
    if earlier:
        reader.expect(f"Else if {method}, then")
        readonly, = reader.match("Throw " + ERROR, 1)
    reader.expect("Else,")
    error, call = accessor(reader, entry, obj, slot, write=True)
    reader.expect("Return ~unused~.")
    return f"""fn Calls::private_set<X>(
    vm: Calls<PrivateHeap<X>>,
    obj: ℕ,
    key: PrivateName,
    value: Value,
) → Eval<PrivateHeap<X>, Unit> {{
    let entries <- PrivateHeap::read(obj);
    match PrivateElement::find(entries, key) {{
        None => vm.ops.error({missing}),
        Some(entry) => match entry.item {{
            Behavior(PrivateMethod(_)) => vm.ops.error({readonly}),
            PrivateField(_) => PrivateHeap::write(obj, PrivateElement::update(entries, key, value)),
            Behavior(PrivateAccessor(_, None)) => vm.ops.error({error}),
            Behavior(PrivateAccessor(_, Some(id))) => {call},
        }},
    }}
}}"""


def private_operation(rule):
    reader = Reader(rule)
    obj = reader.names["_O_"]
    if rule.name == "PrivateElementFind":
        code = find(reader, obj)
    elif rule.name in ("PrivateFieldAdd", "PrivateMethodOrAccessorAdd"):
        code = add(reader, obj, rule.name == "PrivateFieldAdd")
    elif rule.name in ("PrivateGet", "PrivateSet"):
        entry = reader.bind(f"PrivateElementFind({obj}, {reader.names['_P_']})")
        missing = refusal(reader, f"{entry} is ~empty~")
        code = (get if rule.name == "PrivateGet" else put)(reader, entry, obj, missing, rule.accessor_field)
    else:
        raise ValueError(f"unsupported private operation {rule.name}")
    reader.finish()
    return code
