"""A second reading of four decisions from ESMeta, without the step parser."""
from element_table import TAGS, XREF
from source import ELEMENT_LOOKUPS, ELEMENT_PREDICATES, NO_TEAR
from structured import block, operation, reference, require, unwrap

NAMES = {"IsBigIntElementType": "is_bigint", "IsUnsignedElementType": "is_unsigned",
         "IsUnclampedIntegerElementType": "is_unclamped_integer"}
ORDER = {"init": "OrderInit", "unordered": "OrderUnordered", "seq-cst": "SeqCst"}


def contains(test, argument, negated):
    condition = unwrap(test, "IsAreCondition")
    require(condition["negation"] is negated, "unexpected polarity")
    value, = condition["left"]
    require(reference(value) == argument, "wrong argument for membership")
    items = [unwrap(it, "EnumLiteral")["name"] for it in condition["right"]]
    require(len(set(items)) == len(items) > 0, "empty or duplicate choice")
    return items


def yields(test, argument):
    cond = unwrap(test, "IsAreCondition")
    op, = cond["left"]
    name, args = operation(op)
    arg, = args
    require(cond["negation"] is False and cond["right"] == [{"TrueLiteral": {}}], "expected a positive test")
    require(reference(arg) == argument and name in NAMES, "wrong predicate argument or callee")
    return f"t.{NAMES[name]}()"


def branches(body):
    *steps, last = block(body)
    require(last == {"ReturnStep": {"expr": {"FalseLiteral": {}}}}, "expected final false")
    result = []
    for step in steps:
        branch = unwrap(step, "IfStep")
        require(branch["thenStep"] == {"ReturnStep": {"expr": {"TrueLiteral": {}}}}
                and branch["elseStep"] is None, "expected a single return of true")
        result.append(branch["cond"])
    return result


def lookup(rule, body):
    # ESMeta leaves the whole table lookup as prose. Check it and name
    # the actual column. Table rows are checked by the ecmarkup reader.
    step, = block(body)
    phrase = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
    name, = (p[0] for p in rule.parameters)
    label, field = ("Type", "element") if rule.name == "TypedArrayElementType" else ("Size", "size")
    expected = f"Return the Element {label} value specified in {XREF} for {name}.[[TypedArrayName]]."
    require(phrase == {"block": None, "str": expected}, "expected the constructor table lookup")
    return f"""theorem meta_{rule.name}(n: TypedArrayName): n.element_{label.lower()}() = n.row().{field} {{
    Refl()
}}"""


def witness(rule, body):
    if rule.clause in ELEMENT_LOOKUPS:
        return lookup(rule, body)
    args = [p[0][1:-1] for p in rule.parameters]
    name = f"meta_{rule.name}"
    if rule.clause in ELEMENT_PREDICATES:
        test, = branches(body)
        tags = contains(test, args[0], False)
        require(set(tags) <= TAGS.keys(), "unexpected element type")
        tests = " || ".join(f"t == E{TAGS[t]}" for t in tags)
        return f"""fn {name}(t: ArrayElement) → Bool {{ {tests} }}

theorem {name}_agrees(t: ArrayElement): {name}(t) = t.{NAMES[rule.name]}() {{
    match t {{ _ => Refl() }}
}}"""

    require(rule.clause == NO_TEAR, "unexpected no-tear clause")
    first, second = branches(body)
    both = unwrap(second, "CompoundCondition")
    require(both["op"] == {"And": {}}, "expected both conditions")
    p, q = yields(first, args[0]), yields(both["left"], args[0])
    excluded = contains(both["right"], args[1], True)
    require(set(excluded) <= ORDER.keys(), "unknown memory order")
    tests = " || ".join(f"o == {ORDER[k]}" for k in excluded)
    return f"""fn {name}(t: ArrayElement, o: MemoryOrder) → Bool {{ {p} || ({q} && ! ({tests})) }}

theorem {name}_agrees(t: ArrayElement, o: MemoryOrder): {name}(t, o) = t.no_tear(o) {{
    match t {{ _ => Refl() }}
}}"""
