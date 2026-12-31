"""Audit strictness from ESMeta without mistaking an assumption for agreement."""
import strict_schema as s
from parameter_tree import literal, nonterminal
from structured import block, reference, require, unwrap


def collect(found, name, head, obj):
    if "SyntaxDirectedOperationHead" not in head:
        return
    info = unwrap(head, "SyntaxDirectedOperationHead")
    op = info["methodName"]
    if op not in s.ALTERNATIVES:
        return
    alt = unwrap(info["target"], "Target")
    require(info["isStatic"] is True and info["withParams"] == [] and info["retTy"] == "a Boolean",
            "expected static nullary Boolean SDO")
    require(type(alt["idx"]) is type(alt["subIdx"]) is int, "expected integer grammar indices")
    require(name in s.TARGETS and name not in found and name == (
        f"{alt['lhsName']}[{alt['idx']},{alt['subIdx']}].{op}"), "wrong strictness target")
    found[name] = obj


def returned(step):
    return literal(unwrap(step, "ReturnStep")["expr"])


def cases(steps):
    guard, last = steps
    data = unwrap(guard, "IfStep")
    require(data["elseStep"] is None, "unexpected else")
    return data["cond"], returned(data["thenStep"]), returned(last)


def predicate(condition, op):
    test = unwrap(condition, "PredicateCondition")
    require(test["negation"] is False and test["op"] == {op: {}}, f"expected positive {op} test")
    return test["expr"]


def strict(body, prose):
    require(not prose, "unexpected prose in IsStrict")
    cond, yes, no = cases(block(body))
    subject = unwrap(predicate(cond, "StrictMode"), "SourceTextExpression")
    require(reference(subject["expr"]) == "node", "expected source text of the supplied node")
    return f"""theorem esmeta_is_strict(node: Strict::Code):
    Strict::is_strict(node) = if Strict::mode(node) {{ {yes} }} else {{ {no} }}
{{ Refl() }}"""


TEST = "If the Directive Prologue of |FunctionBody| contains a Use Strict Directive, return *true*."


def function_body(steps, prose):
    # An unparsed step, explicitly justified from the prose rather
    # than presented as an independently structured condition.
    first, last = steps
    raw = unwrap(unwrap(first, "YetStep")["expr"], "YetExpression")
    require(raw == {"str": TEST, "block": None} and prose == [TEST], "wrong directive test")
    other = returned(last)
    return f"""theorem esmeta_directive_prose(body: List<Strict::Item>):
    Strict::function_body(body) = if Strict::contains(body) {{ true }} else {{ {other} }}
{{ Refl() }}"""


def script(name, steps):
    # Parser.scala specialCond assumes strict Script code. Check the
    # assumption at its actual position and keep both presence cases.
    cond, yes, no = cases(steps)
    both = unwrap(cond, "CompoundCondition")
    require(both["op"] == {"And": {}} and nonterminal(predicate(both["left"], "Present")) == "ScriptBody",
            "expected a ScriptBody presence test")
    assumed = literal(unwrap(both["right"], "ExpressionCondition")["expr"])
    require(assumed == "true", "unexpected ScriptIsStrict assumption")
    present = name == "Script[0,1].ScriptIsStrict"
    args = "(body: List<Strict::Item>)" if present else ""
    value = "Some(body)" if present else "None"
    bit = "true" if present else "false"
    return f"""theorem esmeta_assumed_{bit}{args}:
    Strict::assumed({value}) = if {bit} && {assumed} {{ {yes} }} else {{ {no} }}
{{ Refl() }}"""


def witness(rule, name, body, prose):
    op = s.METHOD[rule.clause]
    steps = block(body)
    if op == s.BODY:
        return function_body(steps, prose)
    require(not prose, "unparsed strictness SDO")
    if op == s.SCRIPT:
        return script(name, steps)
    only, = steps
    arrow = "arrow" if op == s.ARROW else "async_arrow"
    if rule.production == s.ALTERNATIVES[op][0]:
        return f"theorem esmeta_{arrow}_expression: Strict::{arrow}(ExpressionBody) = {returned(only)} {{ Refl() }}"
    site = unwrap(unwrap(only, "ReturnStep")["expr"], "InvokeSyntaxDirectedOperationExpression")
    child = "FunctionBody" if op == s.ARROW else "AsyncFunctionBody"
    require(site["tag"] == {"None": {}} and site["prefix"] is None and site["args"] == []
            and site["name"] == s.BODY and nonterminal(site["base"]) == child, "wrong body delegation")
    return f"""theorem esmeta_{arrow}_block(body: List<Strict::Item>):
    Strict::{arrow}(BlockBody(body)) = Strict::function_body(body)
{{ Refl() }}"""
