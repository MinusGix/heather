"""An expression language for the eight scope computations.

A reference keeps its syntactic occurrence even when an earlier
optional child is absent. Inline each local definition exactly once.
The ESMeta reader constructs the same expressions independently.
"""
from dataclasses import dataclass
import re

from parameter_model import require
import scope_grammar as g
from source import PARAMETER


@dataclass(frozen=True)
class Ref:
    node: str
    ordinal: int = 0


@dataclass(frozen=True)
class Call:
    op: str
    base: Ref


@dataclass(frozen=True)
class Single:
    item: Ref | Call


@dataclass(frozen=True)
class Join:
    items: tuple["Expr", ...] = ()


@dataclass(frozen=True)
class When:
    base: Ref
    child: str  # Empty for an optional nonterminal presence test.
    yes: "Expr"
    no: "Expr"


Expr = Call | Single | Join | When

# Only one rule returns its receiver, the default expression export.
SELF = Ref("ExportDeclaration", -1)
VAR = PARAMETER.pattern


def reference(s):
    m = re.fullmatch(r"(?:the (first|second) )?\|([A-Za-z]+)\|", s)
    require(m, f"expected a child, got {s}")
    return Ref(m[2], (None, "first", "second").index(m[1]))


def condition(s):
    if s.endswith(" is present"):
        base = s.removesuffix(" is present")
        if base == "the |StatementList|":
            return Ref("StatementList"), ""
        ref = reference(base)
        require(ref.ordinal, "expected a qualified presence test")
        return ref, ""
    if s == "|ExportDeclaration| is `export` |VariableStatement|":
        return Ref("ExportDeclaration"), "VariableStatement"
    if m := re.fullmatch(r"\|([A-Za-z]+)\| is (.+)", s):
        node, child = g.TESTS.get(m[2], (None, None))
        require(node == m[1], f"invalid grammar test on {s}")
        return Ref(node), child
    raise ValueError(f"unsupported scope condition {s}")


def expression(s, local):
    if s == "a new empty List":
        return Join()
    if PARAMETER.fullmatch(s):
        require(s in local, f"unbound or reused scope variable {s}")
        return local.pop(s)
    if m := re.fullmatch(r"the ([A-Za-z]+) of (.+)", s):
        return Call(m[1], reference(m[2]))
    if m := re.fullmatch(r"the list-concatenation of (.+?) and (.+)", s):
        prefix, last = m.groups()
        parts = [prefix]
        if "," in prefix:
            require(prefix.endswith(","), "expected and before the final operand")
            parts = prefix[:-1].split(", ")
            require(len(parts) == 2, "expected three operands")
        return Join(tuple(expression(p, local) for p in [*parts, last]))
    if m := re.fullmatch(r"« (.+) »|a List whose sole element is (.+)", s):
        body = m[1] or m[2]
        if body == "this |ExportDeclaration|":
            return Single(SELF)
        if body.startswith("|"):
            return Single(reference(body))
        return Single(expression(body, local))
    raise ValueError(f"unsupported scope expression {s}")


def result(steps, local):
    """Read a block ending in a single return or a guarded return."""
    while steps:
        line, *steps = steps
        if m := re.fullmatch(rf"1\. Let ({VAR}) be (.+)\.", line):
            require(m[1] not in local, f"duplicate binding {m[1]}")
            local[m[1]] = expression(m[2], local)
            continue
        if m := re.fullmatch(rf"1\. If (.+), let ({VAR}) be (.+)\.", line):
            base, child = condition(m[1])
            require(not child and m[2] not in local and steps, "invalid optional scope binding")
            other = re.fullmatch(rf"1\. Else, let ({VAR}) be (.+)\.", steps.pop(0))
            require(other and other[1] == m[2], "missing or different binding in else arm")
            local[m[2]] = When(base, child, expression(m[3], {}), expression(other[2], {}))
            continue
        if m := re.fullmatch(r"1\. If (.+), (?:then|return (.+)\.)", line):
            base, child = condition(m[1])
            require(not local, "unexpected binding before scope guard")
            yes = []
            if m[2]:
                yes.append("1. Return " + m[2] + ".")
            else:
                while steps and steps[0].startswith("  "):
                    yes.append(steps.pop(0)[2:])
            return When(base, child, result(yes, {}), result(steps, {}))
        if m := re.fullmatch(r"1\. Return (.+)\.", line):
            value = expression(m[1], local)
            require(not local and not steps, "unused binding or unreachable scope step")
            return value
        raise ValueError(f"unsupported scope step {line}")
    raise ValueError("missing scope result")
