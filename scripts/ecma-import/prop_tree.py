"""Check each PropName receiver and the full ESMeta term for that receiver."""
import prop_grammar as g
import prop_model as model
from structured import require
from tree_patterns import let, node, op, project, read, returns, steps, syntax


def collect(found, name, head, obj):
    if head.get("SyntaxDirectedOperationHead", {}).get("methodName") != g.OP:
        return
    require(name in g.EXPLICIT and name not in found, f"unexpected PropName target {name}")
    alt, = (a for n in g.SHAPES for a in g.variants(n) if a.target == name)
    project(head, node("SyntaxDirectedOperationHead",
                       target=node("Target", lhsName=alt.node, idx=alt.index, subIdx=alt.sub),
                       methodName=g.OP, isStatic=True, withParams=[], retTy="~empty~ or a String"))
    found[name] = obj


def witness(rule, alt, parsed, prose=()):
    require(not prose, "all PropName steps must be structured")
    branch, _ = model.read(rule)
    if alt.rhs == "NumericLiteral":
        pattern = steps(let("nbr", syntax("NumericLiteral", "NumericValue", prefix="the")),
                        returns(op("! ToString", read("nbr"))))
        params = "(n: Numeric, d: DecimalFormat)"
        call = "(n, d)"
        expected = "Some(StaticKey::numeric(n).to_string(d))"
    elif alt.rhs in ("IdentifierName", "IdentifierReference", "StringLiteral"):
        method = "SV" if alt.rhs == "StringLiteral" else "StringValue"
        pattern = steps(returns(syntax(alt.rhs, method, prefix="the")))
        params, call, expected = "(s: JSString)", "(s)", "Some(s)"
    elif "ClassElementName" in alt.children or "PropertyName" in alt.children:
        child = "ClassElementName" if "ClassElementName" in alt.children else "PropertyName"
        pattern = steps(returns(syntax(child, "PropName", prefix="the")))
        params, call, expected = "(s: Option<JSString>)", "(s)", "s"
    else:
        pattern = steps(returns(node("EnumLiteral", name="empty")))
        params, call, expected = "", "", "(None: Option<JSString>)"
    project(parsed["body"], pattern)
    label = f"esmeta_prop_{alt.node}_{alt.index}_{alt.sub}"
    return (f"// {alt.target}\ntheorem {label}{params}:\n"
            f"    {branch.name}{call} = {expected}\n{{ Refl() }}")
