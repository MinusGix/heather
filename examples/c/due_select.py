"""Recover a linked pair of records from the selected libuv translation unit.

Use a trusted audit. Selection and C layout are proposed by ordinary tools.
The instruction list, meaning of the selected function and conclusions about
these bytes are checked separately by Heather.
"""

import json
from pathlib import Path
import re

from accessors import ID, observations
from audit import symbols
from flags import direct_members, unique
from footprint import hints
from k1 import require
from leaves import definition, offsets
from matrix import indexed
import object_tables
from read import Unsupported, invoke, sha256


NAME = "uv_timer_get_due_in"
BODY = re.compile(rb"uint64_t\s+(" + ID + rb")\s*\(\s*const\s+(" + ID + rb")\s*\*\s*" + ID +
                  rb"\s*\)\s*\{[^{}]*\}")


def declaration(data, ty):
    alias = unique(re.finditer(rb"\btypedef\s+struct\s+(" + ID + rb")\s+" + ty + rb"\s*;", data), "typedef")
    tag = unique(re.finditer(rb"\bstruct\s+" + alias[1] + rb"\s*\{", data), "record")
    return alias.span(), tag.end()


def select(data, loc):
    if not loc:
        raise Unsupported("no unique definition interval")
    m = BODY.fullmatch(data[slice(*loc)])
    if not m or m[1].decode() != NAME:
        raise Unsupported("expected a const pointer to a named record")
    outer, inner = m[2], b"uv_loop_t"
    outer_decl, a = declaration(data, outer)
    inner_decl, b = declaration(data, inner)
    direct = unique(direct_members(data, a, b"timeout", rb"uint64_t"), "timeout declaration")
    link = unique(direct_members(data, a, b"loop", inner + rb"\s*\*"), "loop declaration")
    nested = unique(direct_members(data, b, b"time", rb"uint64_t"), "time declaration")
    spans = dict(outer_type=outer_decl, inner_type=inner_decl, direct=direct.span(), link=link.span(),
                 nested=nested.span(), body=loc)
    require(max(v[1] for k, v in spans.items() if k != "body") <= loc[0], "expected earlier declarations")
    return dict(names=[NAME, outer.decode(), inner.decode(), "timeout", "loop", "time"], spans=spans,
                sha256={key: sha256(data[slice(*span)]) for key, span in spans.items()})


def measure(folder, unit, data, selected):
    name, outer, inner, x, link, y = selected["names"]
    checks = [f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(void *) == 8, "x86-64");
_Static_assert(sizeof(uint64_t) == 8 && (uint64_t)-1 > 0, "unsigned 64-bit values");
_Static_assert(__builtin_types_compatible_p(__typeof__(&{name}), uint64_t (*)(const {outer} *)), "function");"""]
    table = []
    for record, field, ty, kind in [(outer, x, "uint64_t", 2), (outer, link, inner + " *", 3),
                                    (inner, y, "uint64_t", 2)]:
        expr = f"((({record} *)0)->{field})"
        checks.append(f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{expr}), {ty} *), "{field}");')
        table.append(f"    sizeof({record}), _Alignof({record}), __builtin_offsetof({record}, {field}), "
                     f"sizeof({expr}), _Alignof(__typeof__({expr})), {kind}, sizeof({ty})")
    text = ("\n".join(checks) + '\n__attribute__((used, aligned(8), section(".hprobe")))\n'
            'const unsigned long long heather_due[] = {\n' + ",\n".join(table) + '\n};\n')
    return observations(folder, unit, data, text.encode("ascii"), 21)


def machine(obj, abi):
    data = obj.read_bytes()
    table = symbols(obj)
    symbol = table.get(NAME)
    require(symbol and symbol["binding"] == "T", "expected a global definition")
    pc = start = symbol["offset"]
    text, size = (object_tables.elf(data) if abi == "sysv" else object_tables.coff(data))[2:4]
    limit = min([size, *(item["offset"] for item in table.values() if item["offset"] > pc)])
    lines, asm = [], []
    decoding = hints(obj)
    while pc < limit and pc in decoding and len(lines) < 24:
        raw, operation = decoding[pc]
        require(raw and raw == data[text + pc:text + pc + len(raw)], "instruction bytes changed")
        lines.append(raw.hex())
        asm.append(operation)
        pc += len(raw)
        if raw == b"\xc3":
            break
    require(lines and lines[-1] == "c3" and pc <= limit, "expected straight-line code ending with ret")
    if abi == "sysv":
        require(symbol["size"] == pc - start, "unexpected bytes beyond ret")
    require(obj.read_bytes() == data, "object changed while reading the instructions")
    # This chooses a proof term. In particular, a misleading comment in
    # objdump's output cannot change a checked condition or a flag.
    effect = "subtraction"
    if any(op.split()[0] in ("cmp", "cmpq") for op in asm):
        effect = "reverse_comparison" if any(op.startswith("cmovb ") for op in asm) else "comparison"
    return dict(start=start, offset=text + start, instructions=lines, assembly=asm, effect=effect,
                code_sha256=sha256(data[text + start:text + pc]))


def edit(data, body):
    """Change only the guard. Keep the following source coordinates stable."""
    lo, hi = body
    require(data[lo:hi].count(b">=") == 1, "expected one non-strict comparison")
    return data[:lo] + data[lo:hi].replace(b">=", b"> ") + data[hi:]


def compile_expanded(unit, path):
    cc, flag, *args, source = unit["preprocess"]
    require(flag == "-E" and (Path(unit["build"]["directory"]) / source).resolve() == Path(unit["source"]),
            "expected a single input at the end of the preprocessing command")
    # Start with the same expanded bytes. Drop just the options already
    # consumed by preprocessing. In particular, retain ABI and codegen flags.
    flags = [a for a in args if not a.startswith(("-D", "-U", "-I"))]
    obj = path.with_suffix(".o")
    cmd = [cc, *flags, "-x", "cpp-output", "-c", str(path), "-o", str(obj)]
    invoke(cmd, cwd=unit["build"]["directory"])
    return obj, cmd


def collect(inventory, folder, driver, *, change=True):
    record = inventory.read_bytes()
    units = indexed(json.loads(record))
    unit, fn = unique(((u, fs[NAME]) for u, fs in units.values() if NAME in fs), NAME)
    require((driver == "gcc" and "gcc_info" in unit) or (driver == "clang" and "clang_version" in unit),
            f"{inventory} does not contain the expected {driver} selection")
    require(unit["profile"] in ("linux", "mingw"), "expected a SysV or MinGW profile")
    abi = "sysv" if unit["profile"] == "linux" else "windows"
    obj = Path(unit["object"])
    require(sha256(obj.read_bytes()) == unit["object_sha256"]
            and sha256(Path(unit["source"]).read_bytes()) == unit["source_sha256"], "changed source or object")
    data = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(data) == unit["input_sha256"], "changed expansion")
    lookup = offsets(unit, data, (BODY,)) if "gcc_info" in unit else {}
    loc = definition(fn, lookup)
    fields = select(data, loc)
    folder = folder.resolve()
    folder.mkdir()
    (folder / "input.i").write_bytes(data)
    selected = {k: unit[k] for k in ("entry", "profile", "std", "source", "source_sha256", "preprocess",
                                     "input_sha256", "object", "object_sha256")}
    selected.update(abi=abi, driver=driver, inventory=str(inventory.resolve()), inventory_sha256=sha256(record), name=NAME,
                    directory=unit["build"]["directory"],
                    expansion=str(folder / "input.i"), source_fields=fields, measurement=measure(folder, unit, data, fields),
                    machine=machine(obj, abi))
    require(fn["symbol"]["offset"] == selected["machine"]["start"], "symbol moved since inventory")
    if change:
        # First round-trip the untouched .i. Otherwise a change in code
        # could be caused by switching the compiler input format.
        baseline, original = compile_expanded(unit, folder / "input.i")
        same = machine(baseline, abi)
        require(same["instructions"] == selected["machine"]["instructions"],
                "compiling the unchanged expansion changes the selected instructions")
        selected["baseline"] = dict(command=original, object=str(baseline),
                                    object_sha256=sha256(baseline.read_bytes()), machine=same)
        revised = edit(data, loc)
        path = folder / "changed.i"
        path.write_bytes(revised)
        other, cmd = compile_expanded(unit, path)
        selected["edit"] = dict(expansion=str(path), input_sha256=sha256(revised), command=cmd,
                                source_fields=select(revised, loc), object=str(other),
                                object_sha256=sha256(other.read_bytes()), machine=machine(other, abi))
    return selected
