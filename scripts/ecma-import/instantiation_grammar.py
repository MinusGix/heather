"""Resolve the runtime function-declaration operations on the BoundNames trees."""
import re

import bound_grammar as bindings
import syntax_grammar
from constant_grammar import group

HOIST = "HoistableDeclaration"
CREATE = "InstantiateFunctionObject"
IMPLEMENT = {
    "FunctionDeclaration": "InstantiateOrdinaryFunctionObject",
    "GeneratorDeclaration": "InstantiateGeneratorFunctionObject",
    "AsyncGeneratorDeclaration": "InstantiateAsyncGeneratorFunctionObject",
    "AsyncFunctionDeclaration": "InstantiateAsyncFunctionObject",
}
FUNCTIONS = tuple(IMPLEMENT)
SHAPES = {node: bindings.SHAPES[node] for node in (*FUNCTIONS, HOIST)}
# Translate the four implementations before their callers.
OPS = (*IMPLEMENT.values(), CREATE)
PREFIX = "sec-runtime-semantics-"
METHOD = {PREFIX + op.lower(): op for op in OPS}
HEADERS = {key: f"Runtime Semantics: {op} ( _env_: an Environment Record, "
                "_privateEnv_: a PrivateEnvironment Record or *null*, ): an ECMAScript function object"
           for key, op in METHOD.items()}


def source(text):
    return syntax_grammar.source(text, SHAPES, bindings.definition)


def validate(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), SHAPES, bindings.definition)


def variants(node, method=CREATE):
    for _, alt in bindings.variants(node, SHAPES[node], method):
        yield alt


GROUPS = {op: dict(group([a]) for a in variants(node, op)) for node, op in IMPLEMENT.items()}
GROUPS[CREATE] = dict(group(list(variants(node))) for node in FUNCTIONS)
PRODUCTIONS = {key: {prod: alts[0].target for prod, alts in GROUPS[op].items()} for key, op in METHOD.items()}
EXPLICIT = {a.target: alts[0] for groups in GROUPS.values() for alts in groups.values() for a in alts}

# The candidate changes five operation names, and the generator names
# lose "Function". Accept the set together. Verify the oldids links
# and the actual references before aligning names inside these clauses.
RENAME = {op: op.removesuffix("FunctionObject") + ("Declaration" if "Generator" in op else "FunctionDeclaration")
          for op in OPS}
ALIASES = {key: PREFIX + RENAME[op].lower() for key, op in METHOD.items()}


def aliases(text):
    if not any(f'id="{key}"' in text for key in ALIASES.values()):
        return {}
    if any(f' id="{key}"' in text for key in ALIASES):
        raise ValueError("mixed function instantiation editions")
    return ALIASES


def align(text):
    from source import clauses

    if not aliases(text):
        return text
    selected = clauses(text, dict.fromkeys(ALIASES.values()))
    for old, new in ALIASES.items():
        body = selected[new]
        opening = re.fullmatch(r' *<emu-clause id="[^"]+" oldids="([^"]+)" type="sdo">', body.splitlines()[0])
        if not opening or old not in opening[1].split(","):
            raise ValueError(f"missing {old} alias for {new}")
        anchor, rest = body.split("\n", 1)
        if any(re.search(rf"\b{op}\b", rest) for op in OPS):
            raise ValueError(f"mixed operation names in {new}")
        anchor = anchor.replace(f'id="{new}"', f'id="{old}"', 1)
        for op, renamed in RENAME.items():
            rest = re.sub(rf"\b{renamed}\b", op, rest)
        text = text.replace(body, anchor + "\n" + rest)
    return text
