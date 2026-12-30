"""Cross-check the two published algorithms against the release ESMeta logs.

The shared write inside the opaque loop still has a typed subtree. Keep
the four prose fragments explicit, including the AgentSignifier call.
"""
from textwrap import dedent

from call_sites import calls
import creation_tree
from dependencies import Call, scan, signature
import shared_allocation as allocation
from source import read_algorithms
from structured import require

PROSE = {"CreateSharedByteDataBlock": (0, 3, 5), "AllocateSharedArrayBuffer": (4,)}


def compare(rule, obj, *, strict=False):
    name = rule.name
    header = signature(obj["head"])
    widened = rule.header.replace("a non-negative integer", "a math value").replace(
        "a SharedArrayBuffer", "a Shared Array Buffer")
    require(not strict and header == widened, f"{name}: check ESMeta size parameters against non-negative integers")
    require(tuple(dedent(obj["code"]).strip("\n").splitlines()) == rule.steps, f"{name}: source differs")
    body = obj["body"]
    sites = scan(body)
    unparsed = PROSE[name]
    prose = [rule.steps[i].strip()[3:] for i in unparsed]
    require(sites.prose == prose, f"{name}: changed unparsed allocation steps")
    require(creation_tree.steps(body, prose, index_loop=True) == rule.steps, f"{name}: allocation tree differs")
    typed = [Call(call.name, len(call.args), call.marker)
             for i, line in enumerate(rule.steps) if i not in unparsed for call in calls(line)]
    require(sites.named == typed and not sites.other and not sites.assertions, f"{name}: changed calls")
    return len(rule.steps), len(prose), len(typed)


def check(operations, *, strict=False):
    texts = [allocation.snapshot(path) for path in allocation.PINS]
    for path, text in allocation.checked(texts).items():
        require(path.read_bytes() == text.encode(), f"stale {path.name}")
    rules = read_algorithms(texts[1], headers=allocation.HEADERS, productions={})
    counts = [compare(rule, operations[rule.name], strict=strict) for rule in rules]
    steps, prose, typed = map(sum, zip(*counts))
    print(f"Supplemental shared allocation: {steps} source steps including {prose} prose fragments, "
          f"{typed} structured calls. Both signatures widen sizes to math values.")
    print(f"Published diagnostic: {allocation.PUBLISHED}. Only the #4023 alternative emits the caller.")
