"""Check all inputs for a live source session and replay its final set of answers."""

import json
from pathlib import Path
import re
import tempfile

from compile_commands import DIALECTS, Unsupported
import function_proof
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from proof_session import check_selected, confirm
import read
from read import sha256


def checked_input(folder, contracts, rule, command):
    receipt = (folder / "receipt.json").read_bytes()
    info = json.loads(receipt)
    c = info.get("contract", {})
    require(info["status"] == "contract checked" and c.get("name") in contracts
            and c.get("rule") == rule, "start with read.py " + command)
    source = folder / "expanded.i"
    require(info["input_sha256"] == digest(source), "changed preprocessed input")
    name = info["function"]
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name), "unexpected function name")
    definition = source.read_bytes()[slice(*info["definition"])]
    require(sha256(definition) == info["definition_sha256"], "changed definition")
    checked = info["checked"]
    verify_replay(folder, "loaded", dict(checked, sha256=info["graph_sha256"], wire_sha256=info["wire_sha256"]))
    replay = checked["proof"]
    check_selected(folder, "loaded", replay)
    require(replay["roots"] == info["obligations"] == [f"C::Candidate::Parsed::{name}", "C::Candidate::verified"],
            "expected the checked theorem and its definition")
    files = {p: digest(folder / p) for p in ["expanded.i", "loaded.hthr", "loaded.k1", "loaded/proof.k1"]}
    files["receipt.json"] = sha256(receipt)
    inputs = dict(files=files, function=name, definition_sha256=sha256(definition),
                  target=info["target"], std=info["std"])
    return info, inputs


def propose(name, path, target, std, index, contract, expected_imports):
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
    imports, code = function_proof.parts(detail, expanded, profile, contract, bodies, revision=index)
    require(imports == expected_imports, "unexpected imports in a replacement")
    info.update(detail)
    return source, expanded, code, info


def keep(folder, index, source, expanded, info):
    info["copies"] = {}
    for suffix, data in (("c", source), ("i", expanded)):
        key = f"revision{index}.{suffix}"
        (folder / key).write_bytes(data)
        info["copies"][key] = read.sha256(data)


def run_source(folder, out, lines, snapshot, edit):
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    context, inputs = snapshot(folder)
    out.mkdir(parents=True)
    for name in ["loaded.hthr", "expanded.i"]:
        (out / name).write_bytes((folder / name).read_bytes())
        require(digest(out / name) == inputs["files"][name], f"changed {name}")
    path, rows, names, timing, export = edit(out, context, inputs, lines)
    result = dict(inputs=inputs, timing=timing, questions=rows)
    if names:
        result.update(confirm(path, export, names, 40_000_000))
    for name, expected in inputs["files"].items():
        require(digest(folder / name) == expected, f"input changed during replay: {name}")
        if name in ("loaded.hthr", "expanded.i"):
            require(digest(out / name) == expected, f"copy changed during replay: {name}")
    for row in rows:
        if "file" in row:
            require(digest(out / row["file"]) == row["sha256"], "changed question")
        for name, expected in row.get("replacement", {}).get("copies", {}).items():
            require(digest(out / name) == expected, "changed replacement snapshot")
    save(out / "report.json", result)
    return all(row["status"] == "proved" for row in rows)
