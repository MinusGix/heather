"""Check the safe-integer prefix, including the two steps left as prose."""
import re
from textwrap import dedent

from dependencies import signature
from index_format import ANCHOR, pinned, prefix
from structured import block, require, unwrap
from unicode_tree import prose, term, test


def guard(step):
    branch = unwrap(step, "IfStep")
    require(branch["elseStep"] is None, "unexpected alternative in Number::toString")
    return test(branch["cond"]), branch["thenStep"]


def reconstruct(body):
    steps = unwrap(unwrap(body, "BlockStep")["block"], "StepBlock")["steps"]
    require(len(steps) >= 6, "missing Number::toString steps")
    selected = [unwrap(item, "SubStep") for item in steps[:6]]
    directive = {"Directive": {"name": "id", "values": [ANCHOR]}}
    require([sub["directive"] for sub in selected] == [None] * 4 + [directive, None],
            "unexpected Number::toString step labels")
    *guards, choice, output = (sub["step"] for sub in selected)
    for step in guards:
        cond, ret = guard(step)
        yield f"1. If {cond}, return {term(unwrap(ret, 'ReturnStep')['expr'])}."
    # ESMeta leaves the quantified instruction and the final concatenation as Yet.
    sentence = prose(unwrap(choice, "YetStep")["expr"]).replace(" < ", " &lt; ")
    yield f'1. [id="{ANCHOR}"] {sentence}'
    cond, then = guard(output)
    yield f"1. If {cond}, then"
    arms = block(then)
    require(len(arms) >= 2, "missing fixed return")
    test_n, ret = guard(arms[0])
    yield f"  1. If {test_n}, then"
    item, = block(ret)
    title = unwrap(unwrap(item, "YetStep")["expr"], "YetExpression")
    yield "    1. " + title["str"]
    for expr in unwrap(title["block"], "ExprBlock")["exprs"]:
        yield "      * " + prose(expr)


def check(algorithm):
    header, expected = prefix(pinned())
    name = re.search(r"<h1>(.+?)</h1>", header, re.DOTALL)
    require(name and signature(algorithm["head"]) == " ".join(name[1].split()), "Number::toString signature")
    raw = dedent(algorithm["code"]).strip("\n").splitlines()[:len(expected)]
    require(raw == [line.replace(" &lt; ", " < ") for line in expected], "Number::toString raw prefix")
    require(list(reconstruct(algorithm["body"])) == expected, "Number::toString step prefix")
