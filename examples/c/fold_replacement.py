"""Load another implementation into the open proof, keeping the exact expansion for each edit."""

from pathlib import Path
import tempfile

from compile_commands import DIALECTS, Unsupported
from contracts import INFER_FOLD
from fold_questions import IMPORTS, Rule
import function_proof
from k1 import require
import read


def propose(name, path, target, std, index):
    path = Path(path)
    if not path.is_file():
        raise Unsupported(f"expected an existing replacement file, got {path}")
    if target not in read.TARGETS.values() or std not in DIALECTS:
        raise Unsupported("cannot select a Clang profile for this import")
    profile = next(k for k, v in read.TARGETS.items() if v == target)
    source = path.read_bytes()
    info = {}
    with tempfile.TemporaryFile() as dump:
        tree, expanded = read.translation_unit(path, profile, std, receipt=info, dump=dump)
        reader = read.Reader(tree, profile, type_source=expanded, digits=True)
        detail, bodies = read.program_proposal(reader, name, expanded)
    require(source == path.read_bytes() and info["source_sha256"] == read.sha256(source),
            f"replacement changed during preprocessing: {path}")
    if detail["dependencies"]:
        raise Unsupported("expected a single function without helper calls")
    imports, code = function_proof.parts(detail, expanded, profile, INFER_FOLD, bodies, revision=index)
    require(imports == IMPORTS, "unexpected imports in a replacement")
    info.update(detail)
    return source, expanded, code, info


def replacement(folder, context, inputs, index, path):
    source, expanded, code, info = propose(context.name, path, inputs["target"], inputs["std"], index)
    c = info["contract"]
    if (c["element_bits"], c["accumulator_bits"]) != (context.w, context.r):
        raise Unsupported("the element and accumulator widths must agree")
    rule = Rule.parse(c["seed"], c["step"], context.r)
    body, theorem, witness = context.compare(rule, index, replacement=True)
    info["copies"] = {}
    for suffix, data in (("c", source), ("i", expanded)):
        key = f"revision{index}.{suffix}"
        (folder / key).write_bytes(data)
        info["copies"][key] = read.sha256(data)
    return code + body, theorem, witness, info
