"""Heather signatures shared by the text and ESMeta buffer translations."""
from source import (BUFFER_GET, BUFFER_LENGTH, BUFFER_SET, DETACHED, FIXED_BUFFER,
                    GROWABLE, SHARED_BUFFER, SHARED_READ, SIGNIFIER)

PARAMS = {
    "agent": "BufferAgent", "b": "ArrayBuffer", "block": "SharedBlock",
    "index": "ℕ", "t": "ArrayElement", "v": "Numeric", "typed": "Bool",
    "order": "ReadOrder", "endian": "Option<Bool>", "ex": "CandidateExecution",
    "pick": "ReadSource", "nan": "Interchange::Choices",
}
FUNCTIONS = {
    SIGNIFIER: ("BufferAgent", "signifier", "agent", "ℕ"),
    DETACHED: ("ArrayBuffer", "is_detached", "b", "Bool"),
    FIXED_BUFFER: ("ArrayBuffer", "is_fixed", "b", "Bool"),
    SHARED_BUFFER: ("ArrayBuffer", "is_shared", "b", "Bool"),
    GROWABLE: ("ArrayBuffer", "is_growable", "b", "Bool"),
    SHARED_READ: ("SharedBlock", "get_raw_bytes", "block index t typed order agent ex pick",
                 "List<u8> × CandidateExecution"),
    BUFFER_LENGTH: ("ArrayBuffer", "byte_length", "b order agent ex pick", "Option<ℕ × CandidateExecution>"),
    BUFFER_GET: ("ArrayBuffer", "get_value", "b index t typed order endian agent ex pick",
                 "Option<Numeric × CandidateExecution>"),
    BUFFER_SET: ("ArrayBuffer", "set_value", "b index t v typed order endian agent ex nan",
                 "Option<ArrayBuffer × CandidateExecution>"),
}


def signature(clause):
    owner, name, args, result = FUNCTIONS[clause]
    types = PARAMS | ({"order": "MemoryOrder"} if clause == BUFFER_SET else {})
    params = [f"{k}: {types[k]}" for k in args.split()]
    heading = ", ".join(params) if len(params) == 1 else "\n    " + ",\n    ".join(params) + ",\n"
    return owner, name, heading, result, args.replace(" ", ", ")


def definition(clause, body, prefix=""):
    owner, name, params, result, _ = signature(clause)
    return f"fn {owner}::{prefix}{name}({params}) → {result} {{{body}}}"


def compare(rule, body):
    """The other operations stay fixed. Generate one equality per changed body."""
    owner, name, params, _, inputs = signature(rule.clause)
    candidate = definition(rule.clause, body, "candidate_")
    return f"""// {rule.label}
{candidate}

theorem compare_buffer_{name}({params}):
    {owner}::candidate_{name}({inputs}) = {owner}::{name}({inputs})
{{
    Refl()
}}"""