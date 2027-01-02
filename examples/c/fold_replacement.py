"""Load another implementation into the open proof, keeping the exact expansion for each edit."""

from compile_commands import Unsupported
from contracts import INFER_FOLD
from fold_questions import IMPORTS, Rule
from source_session import keep, propose


def replacement(folder, context, inputs, index, path):
    source, expanded, code, info = propose(context.name, path, inputs["target"], inputs["std"], index, INFER_FOLD, IMPORTS)
    c = info["contract"]
    if (c["element_bits"], c["accumulator_bits"]) != (context.w, context.r):
        raise Unsupported("the element and accumulator widths must agree")
    rule = Rule.parse(c["seed"], c["step"], context.r)
    body, theorem, witness = context.compare(rule, index, replacement=True)
    keep(folder, index, source, expanded, info)
    return code + body, theorem, witness, info
