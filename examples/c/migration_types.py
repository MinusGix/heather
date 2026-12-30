"""Match the zlib and Heather declarations in the two compilation units."""

import json
import os
import re
import subprocess

from k1 import require
from read import Reader, sha256, span, translation_unit
from typedefs import lines, scope


def declarations(tree, expanded, client=False):
    """Keep the original text of the prototypes and all required unsigned typedefs."""
    reader = Reader(tree, "linux", type_source=expanded)
    entries = []
    for node in reader.decls:
        if node["kind"] != "FunctionDecl" or node["name"] not in ("compressBound_z", "compressBound"):
            continue
        if any(part["kind"] == "CompoundStmt" for part in node.get("inner", [])):
            continue
        begin, stop = span(node)
        end = re.compile(rb"\s*;").match(expanded, stop)
        require(end, "expected a separate prototype")
        text = expanded[begin:end.end()]
        entries.append({"name": node["name"], "text": text.decode("ascii"), "span": [begin, end.end()]})
    expected = ["compressBound", "compressBound_z"] + (["compressBound_z"] if client else [])
    require([item["name"] for item in entries] == expected, "different set or order of prototypes")
    types = reader.headers.select(entries[0]["span"][0], b" ".join(d["text"].encode("ascii") for d in entries))
    return {"types": types, "prototypes": entries}


def header_line(path, text):
    data = path.read_bytes()
    line = text.encode("ascii")
    require(data.count(line) == 1, f"expected a single declaration of {text} in {path}")
    return {"offset": data.index(line), "text": text}


def client_types(cc, saved, expanded, out):
    record = {}
    tree, data = translation_unit(saved, receipt=record)
    require(data == expanded, "expanded client changed")
    record.update(declarations(tree, data, client=True))
    record["provider"] = header_line(out / "bound.h", record["prototypes"][2]["text"])
    record["wrapper"] = header_line(out / "wrapper.h", "uint64_t checked_bound(uint64_t n);")

    # The two words have the same width on this build. Changing just the
    # typedef must still make the redeclaration of compressBound_z fail.
    alias, = [d for d in record["types"] if d["name"] == "uint64_t"]
    start, end = alias["span"]
    require(data[start:end] == b"typedef __uint64_t uint64_t;", "unexpected uint64_t typedef")
    changed = data[:start] + b"typedef unsigned long long uint64_t;" + data[end:]
    cmd = [cc, "-std=c17", "-fsyntax-only", "-x", "cpp-output", "-"]
    env = {**os.environ, "LC_ALL": "C"}
    subprocess.run(cmd, input=data, env=env, check=True)
    run = subprocess.run(cmd, input=changed, env=env, capture_output=True)
    error = next((line for line in run.stderr.decode(errors="replace").splitlines()
                  if "error: conflicting types" in line and "compressBound_z" in line), None)
    require(run.returncode == 1 and error, f"{cc}: did not diagnose the changed prototype")
    record["control"] = {"command": list(map(str, cmd)), "changed_sha256": sha256(changed), "diagnostic": error}
    return record


def unit(name, info):
    outer, inner = (json.dumps(p["text"]) for p in info["prototypes"][:2])
    return f"""    fn {name} → Headers::UnitText {{
        Headers::UnitText::mk({lines(info['types'])},
            {scope(info['types'])},
            b{outer}, b{inner})
    }}"""


def line(entry):
    return f"""Headers::Line::mk({entry["offset"]}, b{json.dumps(entry["text"])})"""


def evidence(library, client):
    items = client["types"]
    index, = [i for i, d in enumerate(items) if d["name"] == "uint64_t"]
    modified = [*items[:index], {**items[index], "type": "unsigned long long"}, *items[index + 1:]]
    return [unit("lib", library), unit("consumer", client),
            f"""    fn outer_line → Headers::Line {{ {line(client["wrapper"])} }}

    fn inner_line → Headers::Line {{ {line(client["provider"])} }}

    theorem definitions: Headers::Library(lib) {{
        Headers::Library::mk(Headers::Declared::mk(Refl(), Refl()), Refl(), Refl(), Refl(), Refl())
    }}

    theorem prototypes: Headers::Client(consumer, outer_line, inner_line, Proof::header, Second::header) {{
        Headers::Client::mk(Headers::Declared::mk(Refl(), Refl()), Refl(), Refl(), Refl(), Refl(), Refl())
    }}

    fn clash → Headers::Conflict(consumer, inner_line) {{
        Headers::Conflict::mk({lines(items[:index])}, {lines(items[index + 1:])}, Refl(),
            {scope(modified)}, Refl(), Refl(), Refl())
    }}

    theorem conflicting_types:
        Source::Typedef::prototype(DataModel::lp64, clash.now.scope, consumer.inner)
            = Source::Typedef::prototype(DataModel::lp64, clash.now.scope, inner_line.text) → Empty
    {{
        Headers::incompatible(consumer, inner_line, clash)
    }}"""]
