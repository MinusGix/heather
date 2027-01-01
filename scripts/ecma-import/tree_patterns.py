"""Small, closed patterns for matching ESMeta trees independently of ecmarkup.

Match every field, including ordered arguments and completion markers.
A choice captures a value used in the Heather equations. Its alternatives
are explicit, so an unrecognized node cannot become a default branch.
"""
from dataclasses import dataclass

from structured import require


@dataclass(frozen=True)
class Choice:
    label: str
    cases: tuple


def project(actual, pattern):
    found = {}

    def visit(a, p, path):
        if isinstance(p, Choice):
            hits = [v for tree, v in p.cases if type(a) is type(tree) and a == tree]
            require(len(hits) == 1 and p.label not in found, f"{path}: expected one {p.label}")
            found[p.label], = hits
        elif type(a) is not type(p):
            raise ValueError(f"{path}: expected {type(p).__name__}")
        elif isinstance(p, dict):
            require(a.keys() == p.keys(), f"{path}: expected {list(p)}, got {list(a)}")
            for k in p:
                visit(a[k], p[k], f"{path}.{k}")
        elif isinstance(p, list):
            require(len(a) == len(p), f"{path}: expected {len(p)} entries, got {len(a)}")
            for i, (x, y) in enumerate(zip(a, p)):
                visit(x, y, f"{path}[{i}]")
        else:
            require(a == p, f"{path}: expected {p!r}, got {a!r}")

    visit(actual, pattern, "body")
    return found


def node(tag, /, **fields):
    return {tag: fields}


TRUE = node("TrueLiteral")
FALSE = node("FalseLiteral")


def bit(name):
    return Choice(name, ((TRUE, "true"), (FALSE, "false")))


def variable(name):
    return node("Variable", name=name, nt=None)


def field(name):
    return node("FieldLiteral", name=name)


def ref(var, slot=None):
    base = variable(var)
    return base if slot is None else node("Access", base=base, name=slot, kind=node("Field"), form=node("Dot"))


def read(var, slot=None):
    return node("ReferenceExpression", ref=ref(var, slot))


def abrupt(marker, expr):
    require(marker in ("?", "!"), "expected ? or !")
    return node("ReturnIfAbruptExpression", expr=expr, check=marker == "?")


def op(name, *args):
    marker, sep, bare = name.partition(" ")
    expr = node("InvokeAbstractOperationExpression", name=bare if sep else name, args=list(args), tag=node("None"))
    return abrupt(marker, expr) if sep else expr


def syntax(symbol, name="Evaluation", *args, prefix=None):
    base = node("NonterminalLiteral", ordinal=None, name=symbol, flags=[], hasArticle=False)
    call = node("InvokeSyntaxDirectedOperationExpression", base=base, name=name, args=list(args),
                prefix=prefix, tag=node("None"))
    return call


def method(marker, var, slot, *args, effects=False):
    tag = node("AfterCall", c="effects") if effects else node("None")
    return abrupt(marker, node("InvokeMethodExpression", access=ref(var, slot), args=list(args), tag=tag))


def component_call(base, method, *args):
    access = node("Access", base=variable(base), name=method,
                  kind=node("Component", hasPostfix=False), form=node("Dot"))
    return node("InvokeMethodExpression", access=access, args=list(args), tag=node("None"))


def for_each(ty, var, expr, *steps_in_loop):
    return node("ForEachStep", ty=ty, variable=variable(var), expr=expr, forward=True, body=steps(*steps_in_loop))


def pair(left, right, negative=False):
    return node("IsAreCondition", left=[left], right=[right], negation=negative)


def assertion(condition):
    return node("AssertStep", cond=condition)


def prose(text, check=False):
    expr = node("YetExpression", str=text, block=None)
    if check:
        return assertion(node("ExpressionCondition", expr=expr))
    return node("YetStep", expr=expr)


def has_binding(env, name, negative=False):
    return node("HasBindingCondition", ref=variable(env), negation=negative, binding=read(name))


def binary(left, name, right):
    return node("BinaryCondition", left=left, op=node(name), right=right)


def compound(left, name, right):
    return node("CompoundCondition", left=left, op=node(name), right=right)


def predicate(expr, name, negative=False):
    return node("PredicateCondition", expr=expr, negation=negative, op=node(name))


def guard(cond, positive, negative=None, *, comma=True):
    return node("IfStep", cond=cond, thenStep=positive, elseStep=negative,
                elseConfig=node("ElseConfig", newLine=True, keyword="else", comma=comma))


def let(var, expr):
    return node("LetStep", variable=variable(var), expr=expr)


def assign(var, expr, slot=None):
    return node("SetStep", ref=ref(var, slot), expr=expr)


def returns(expr):
    return node("ReturnStep", expr=expr)


def throw(label):
    name = Choice(label, tuple((name, name) for name in ("RangeError", "TypeError")))
    return node("ThrowStep", name=name)


def steps(*items, anchors=None, declared=None):
    entries = []
    for i, step in enumerate(items):
        tag = node("Directive", name="id", values=[anchors[i]]) if anchors and i in anchors else None
        if declared and i in declared:
            require(tag is None, "two directives on one step")
            tag = node("Directive", name="declared", values=[declared[i]])
        entries.append(node("SubStep", directive=tag, step=step))
    return node("BlockStep", block=node("StepBlock", steps=entries))
