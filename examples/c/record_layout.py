"""Extract proposed object layouts and semantic names from Clang.

Offsets in the dump are bits. Retain the original declaration order for
Heather, which computes its own field positions and checks the proposal.
"""

import json
import re

from k1 import require
from read import clang_command, invoke

RECORD = re.compile(
    r"Type: struct ([a-zA-Z_][a-zA-Z_0-9]*)\s+Layout: <ASTRecordLayout\s+"
    r"Size:(\d+)\s+(?:DataSize:\d+\s+)?Alignment:(\d+)\s+FieldOffsets: \[([^]]*)\]>")
UNSIGNED = {"unsigned char": "uchar", "unsigned short": "ushort", "unsigned int": "uint",
            "unsigned long": "ulong", "unsigned long long": "ullong"}


def name(s):
    require(isinstance(s, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", s), f"unsupported name {s!r}")
    return s


def unique(table, key, value):
    require(key not in table, f"duplicate definition of {key}")
    table[key] = value


def octets(raw):
    value = int(raw)
    require(value >= 0 and value % 8 == 0, f"invalid byte boundary at {value} bits")
    return value // 8


def layouts(text):
    out = {}
    for tag, size, align, offsets in RECORD.findall(text):
        unique(out, tag, (octets(size), octets(align), [octets(x) for x in offsets.split(",") if x.strip()]))
    return out


def semantic_type(node, aliases):
    info = node["type"]
    spelling = info.get("desugaredQualType", info["qualType"])
    if spelling in UNSIGNED:
        return "unsigned", UNSIGNED[spelling]
    if spelling == "void *":
        return "opaque", "void"
    if spelling == "void (*)(void)":
        return "callback", "void(void)"
    if spelling.startswith("enum "):
        return "enumeration", name(spelling[5:])
    if spelling.endswith(" *"):
        inner = spelling[:-2]
        if inner.startswith("struct "):
            return "pointer", name(inner[7:])
        if inner in aliases and aliases[inner][0] == "record":
            return "pointer", aliases[inner][1]
    if spelling.startswith("struct "):
        return "record", name(spelling[7:])
    require(spelling in aliases, f"unsupported C type {spelling}")
    return aliases[spelling]


def inspect(tree, sizes, function):
    aliases, enums, records, functions = {}, {}, {}, {}
    for decl in tree["inner"]:
        if decl.get("isImplicit"):
            continue
        key = name(decl.get("name"))
        kind = decl["kind"]
        if kind == "TypedefDecl":
            unique(aliases, key, semantic_type(decl, aliases))
        elif kind == "EnumDecl":
            values = []
            for x in decl["inner"]:
                require(x["kind"] == "EnumConstantDecl", f"unexpected enum item in {key}")
                value = int(x["inner"][0]["value"])
                require(0 <= value < 2**31, f"expected a nonnegative int for {x['name']}")
                values.append((name(x["name"]), value))
            unique(enums, key, values)
        elif kind == "RecordDecl":
            if not decl.get("completeDefinition"):
                continue
            require(key in sizes, f"missing layout for struct {key}")
            size, align, positions = sizes[key]
            fields = []
            for field, at in zip(decl["inner"], positions, strict=True):
                require(field["kind"] == "FieldDecl" and not field.get("isBitfield"), f"unsupported field in {key}")
                fields.append(dict(name=name(field.get("name")), at=at, type=semantic_type(field, aliases)))
            unique(records, key, dict(size=size, align=align, fields=fields))
        elif kind == "FunctionDecl":
            params = [(name(x["name"]), semantic_type(x, aliases)) for x in decl["inner"] if x["kind"] == "ParmVarDecl"]
            unique(functions, key, params)
        else:
            raise ValueError(f"unexpected declaration {kind}")
    require(list(functions) == [function], "expected the one named function")
    return dict(aliases=aliases, enums=enums, records=records, function=function, params=functions[function])


def proposal(file, target):
    cc = clang_command(target, "c17") + ["-pedantic-errors", "-fsyntax-only", "-x", "c"]
    tree = json.loads(invoke([*cc, "-Xclang", "-ast-dump=json", "-"], file.data))
    dump = invoke([*cc, "-Xclang", "-fdump-record-layouts-simple",
                   "-Xclang", "-fdump-record-layouts-complete", "-"], file.data)
    return inspect(tree, layouts(dump.decode("ascii")), file.header.name)
