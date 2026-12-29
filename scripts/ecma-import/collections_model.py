"""Lower a small language of keyed-collection operations and live-entry scans."""
from dataclasses import dataclass
import re

from references import Reader
from source import COLLECTION_BUILTINS, PARAMETER

RECORD = "Record { [[Key]], [[Value]] }"
DATA = {"Map": RECORD, "Set": "element"}
VALUES = {"*true*": "Boolean(true)", "*false*": "Boolean(false)", "*undefined*": "Undefined"}


def require_slot(r):
    obj, name = r.names["_O_"], r.names["_internalSlot_"]
    r.expect(f"If {obj} is not an Object, throw a *TypeError* exception.")
    r.expect(f"If {obj} does not have an {name} internal slot, throw a *TypeError* exception.")
    r.expect("Return ~unused~.")
    # The successful path carries the checked object through the
    # continuation. The specification's result forgets its identity.
    return """fn PropertyOps::checked_slot<S, K>(ops: PropertyOps<S>, obj: Value, slot: K, has: ℕ → K → Bool) → Eval<S, ℕ> {
    match obj {
        Object(id) => if has(id, slot) { Eval::pure(id) } else { ops.error(TypeError) },
        _ => ops.error(TypeError),
    }
}

fn PropertyOps::require_internal_slot<S, K>(
    ops: PropertyOps<S>,
    obj: Value,
    slot: K,
    has: ℕ → K → Bool,
) → Eval<S, Unit> {
    ops.checked_slot(obj, slot, has).map(λ _ => ())
}"""


def canonical(r, name):
    r.expect(f"Set {name} to CanonicalizeKeyedCollectionKey({name}).")


def entry(r, owner, data):
    item, = r.match("For each " + re.escape(DATA[owner]) + " (" + PARAMETER.pattern
                    + ") of " + re.escape(data) + ", do")
    if item in r.bound:
        raise ValueError("collection entry shadows a live binding")
    # This name goes out of scope after the loop. In particular the
    # later record to append may have the same spelling.
    key = item + ".[[Key]]" if owner == "Map" else item
    return item, key


def count(r, owner, data):
    n = r.bind("0")
    _, key = entry(r, owner, data)
    r.expect(f"If {key} is not ~empty~, set {n} to {n} + 1.", 1)
    return n


def set_data(r, name):
    data = r.names["_setData_"]
    if name == "SetDataSize":
        n = count(r, "Set", data)
        r.expect(f"Return {n}.")
        return "fn set_data_size(rows: Rows<Unit>) → ℕ { Rows::count(rows) }"
    value = r.names["_value_"]
    if name == "SetDataHas":
        r.expect(f"If SetDataIndex({data}, {value}) is ~not-found~, return *false*.")
        r.expect("Return *true*.")
        return """fn set_data_has(rows: Rows<Unit>, value: Value) → Bool {
    set_data_index(rows, value).is_some()
}"""
    canonical(r, value)
    size = r.bind(f"the number of elements in {data}")
    i = r.bind("0")
    r.expect(f"Repeat, while {i} &lt; {size},")
    e = r.bind(f"{data}[{i}]", 1)
    r.expect(f"If {e} is not ~empty~ and {e} is {value}, then", 1)
    r.expect(f"Return {i}.", 2)
    r.expect(f"Set {i} to {i} + 1.", 1)
    r.expect("Return ~not-found~.")
    # Each entry, including a hole, increments the index once. The
    # length of the prefix is the index at the first successful test.
    return """fn set_data_index(rows: Rows<Unit>, value: Value) → Option<ℕ> {
    let key := value.canonicalize_keyed_collection_key();
    match Rows::locate(rows, λ k => k == key) {
        Absent => None,
        Found(prefix, _, _, _) => Some(prefix.len()),
    }
}"""


def vacancy(r, owner, data, item, depth):
    if owner == "Map":
        r.expect(f"Set {item}.[[Key]] to ~empty~.", depth)
        r.expect(f"Set {item}.[[Value]] to ~empty~.", depth)
    else:
        r.expect(f"Replace the element of {data} whose value is {item} with an element whose value is ~empty~.", depth)


def result(text, values):
    if text not in values:
        raise ValueError(f"unexpected collection return {text}")
    return values[text]


@dataclass(frozen=True)
class Hit:
    edit: str
    answer: str

    def emit(self, kind, rows):
        used = ("prefix" if self.edit else "_", "stored" if self.edit == "Live(stored, value)" else "_",
                "current" if self.answer == "current" else "_", "suffix" if self.edit else "_")
        pattern = ", ".join(used)
        lines = [f"    if let Found({pattern}) := Rows::locate({rows}, λ k => k.same_value(key)) {{"]
        if self.edit:
            write = f"Collections::write_{kind}<S>(id, prefix ++ [{self.edit}, ..suffix])"
            lines.append(f"        return {write}.map(λ _ => {self.answer});")
        else:
            lines.append(f"        return Eval::pure({self.answer});")
        lines.append("    }")
        return lines


def scan(r, owner, data, key, values, value):
    item, field = entry(r, owner, data)
    prefix = f"If {field} is not ~empty~ and SameValue({field}, {key}) is *true*, "
    clause, = r.match(re.escape(prefix) + r"(.+)", 1)
    local = dict(values)
    edit = ""
    if clause == "then":
        if r.index >= len(r.lines):
            raise ValueError("missing collection hit body")
        if value and r.lines[r.index].strip() == f"1. Set {item}.[[Value]] to {value}.":
            r.expect(f"Set {item}.[[Value]] to {value}.", 2)
            edit = "Live(stored, value)"
        elif not r.lines[r.index].strip().startswith("1. Return "):
            vacancy(r, owner, data, item, 2)
            edit = "Vacant"
        answer, = r.match(r"Return (.+)\.", 2)
    elif m := re.fullmatch(r"return (.+)\.", clause):
        answer = m[1]
    else:
        raise ValueError("unrecognized collection hit branch")
    # A field returned after an assignment denotes the new value.
    # No field of a vacated record is a JavaScript result.
    if owner == "Map" and edit != "Vacant":
        local[item + ".[[Value]]"] = "value" if edit else "current"
    return Hit(edit, result(answer, local))


def append_entry(r, owner, data, key, value):
    if owner == "Map":
        if not value:
            raise ValueError("no payload for Map append")
        item = r.bind(f"the Record {{ [[Key]]: {key}, [[Value]]: {value} }}")
    else:
        item = key
    r.expect(f"Append {item} to {data}.")


def body(r, owner, method, data, receiver):
    kind = owner.lower()
    rows = f"    let rows <- Collections::read_{kind}<S>(id);"
    if method == "clear":
        item, _ = entry(r, owner, data)
        vacancy(r, owner, data, item, 1)
        r.expect("Return *undefined*.")
        return [rows, f"    let _ <- Collections::write_{kind}(id, Rows::clear(rows));",
                "    Eval::pure(Undefined)"]
    if method == "size":
        if owner == "Set":
            n = r.bind(f"SetDataSize({data})")
            size = "set_data_size"
        else:
            n = count(r, owner, data)
            size = "Rows::count"
        r.expect(f"Return 𝔽({n}).")
        return [rows, f"    Eval::pure(Collections::size({size}(rows)))"]

    key = r.names["_key_" if owner == "Map" else "_value_"]
    value = r.names.get("_value_") if owner == "Map" else None
    callback = r.names.get("_callback_")
    lines = []
    if callback:
        r.expect(f"If IsCallable({callback}) is *false*, throw a *TypeError* exception.")
        lines.extend(["    if ! callback.is_callable(rt.vm.has_call) {",
                      "        return rt.vm.ops.error(TypeError);", "    }"])
    canonical(r, key)
    lines.append("    let key := input.canonicalize_keyed_collection_key();")
    values = {**VALUES, receiver: "receiver", key: "key"}
    if value:
        values[value] = "value"
    if callback:
        first = scan(r, owner, data, key, values, None)
        lines.append(rows.replace("let rows", "let initial"))
        lines.extend(first.emit(kind, "initial"))
        value = r.bind(f"? Call({callback}, *undefined*, « {key} »)")
        values[value] = "value"
        r.expect(f"NOTE: The Map may have been modified during execution of {callback}.")
        lines.append("    let value <- rt.vm.call(callback, Undefined, Some([key]));")

    # Take the snapshot for each loop at its own program point. On a
    # computed insertion the callback may have inserted the key itself.
    hit = scan(r, owner, data, key, values, value)
    lines.append(rows)
    lines.extend(hit.emit(kind, "rows"))
    if method in ("add", "set", "getOrInsert", "getOrInsertComputed"):
        append_entry(r, owner, data, key, value)
        payload = "value" if owner == "Map" else "()"
        lines.append(f"    let _ <- Collections::write_{kind}(id, rows ++ [Live(key, {payload})]);")
    answer, = r.match(r"Return (.+)\.")
    lines.append(f"    Eval::pure({result(answer, values)})")
    return lines


def builtin(r, name):
    owner, _, method = name.removeprefix("get ").split(".")
    kind = owner.lower()
    slot = owner + "Data"
    receiver = r.bind("the *this* value")
    r.expect(f"Perform ? RequireInternalSlot({receiver}, [[{slot}]]).")
    data = receiver + ".[[" + slot + "]]"
    symbol = re.sub(r"[A-Z]", lambda m: "_" + m[0].lower(), method)
    args = ", ".join("input" if i == 0 else param[1:-1] for i, param in enumerate(r.names))
    head = f"fn Keyed::{kind}_{symbol}<S>(rt: Keyed<S>, receiver" + (", " + args if args else "")
    return "\n".join([head + ": Value) → Eval<Collections<S>, Value> {",
                      f"    let id <- rt.vm.ops.checked_slot(receiver, {slot}, rt.has_slot);",
                      *body(r, owner, method, data, receiver), "}"])


def operation(rule):
    r = Reader(rule)
    if rule.name == "RequireInternalSlot":
        code = require_slot(r)
    elif rule.clause in COLLECTION_BUILTINS:
        code = builtin(r, rule.name)
    elif rule.name in ("SetDataIndex", "SetDataHas", "SetDataSize"):
        code = set_data(r, rule.name)
    else:
        raise ValueError(f"unknown collection rule {rule.name}")
    r.finish()
    return code
