"""Find one unsigned field assignment and any direct getter of that field.

Start from a trusted audit. Use its preprocessor and check the exact
object, source, and expanded bytes before proposing any statement.
"""

from pathlib import Path
import json
import re

from accessors import ID, observations
from flags import direct_members, unique
from frame import proposals
from k1 import require
from leaves import definition, offsets
from matrix import indexed
from read import Unsupported, invoke, sha256


TYPE = rb"(?:unsigned\s+int|uint64_t)"
SET = re.compile(
    rb"void\s+(" + ID + rb")\s*\(\s*(?P<record>" + ID + rb")\s*\*\s*(?P<obj>" + ID +
    rb")\s*(?:,\s*(?P<ty>" + TYPE + rb")\s+(?P<arg>" + ID + rb")\s*)?\)\s*\{\s*(?P=obj)\s*->\s*"
    rb"(?P<field>" + ID + rb")\s*=\s*(?P<value>" + ID + rb"|0|[1-9][0-9]*)\s*;\s*\}")


def select(data, loc, name):
    if not loc:
        raise Unsupported("no definition interval")
    m = SET.fullmatch(data[slice(*loc)])
    if not m or m[1].decode() != name:
        raise Unsupported("expected a direct member assignment")
    ty, field = m["record"], m["field"]
    alias = unique(re.finditer(rb"\btypedef\s+struct\s+(" + ID + rb")\s+" + ty + rb"\s*;", data), "typedef")
    tag = unique(re.finditer(rb"\bstruct\s+" + alias[1] + rb"\s*\{", data), "record")
    member = unique(direct_members(data, tag.end(), field, TYPE), "unsigned member")
    wide = member[0].startswith(b"uint64_t")
    info = dict(name=name, record=ty.decode(), field=field.decode(), width="wide" if wide else "uint")
    if m["arg"]:
        if m["arg"] != m["value"] or wide != (m["ty"] == b"uint64_t"):
            raise Unsupported("expected the second parameter of the same type")
    else:
        if not m["value"].isdigit() or int(m["value"]) >= 2 ** 31:
            raise Unsupported("expected an int literal")
        info["literal"] = int(m["value"])
    info["spans"] = dict(declaration=alias.span(), member=member.span(), body=loc)
    info["sha256"] = {k: sha256(data[slice(*span)]) for k, span in info["spans"].items()}
    return info


def measure(folder, unit, expanded, info):
    folder.mkdir()
    record = info["record"]
    ty = "uint64_t" if info["width"] == "wide" else "unsigned int"
    extra = "" if "literal" in info else ", " + ty
    field = f"((({record} *)0)->{info['field']})"
    probe = f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(void *) == 8, "target");
_Static_assert(sizeof(int) == 4 && (({ty})-1) > 0, "unsigned");
_Static_assert(__builtin_types_compatible_p(__typeof__(&{field}), {ty} *), "ordinary member");
_Static_assert(__builtin_types_compatible_p(__typeof__(&{info['name']}), void (*)({record} *{extra})), "setter");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_assignment[] = {{
    sizeof({record}), _Alignof({record}), __builtin_offsetof({record}, {info['field']}),
    sizeof({field}), _Alignof(__typeof__({field})), 2, sizeof({ty})
}};
"""
    return observations(folder, unit, expanded, probe.encode(), 7)


def getter(unit, expanded, info):
    """Reuse the audit's measured, direct getter only when it has the same source member."""
    for i, f in enumerate(unit["definitions"]):
        detail = f.get("attempt", {})
        if detail.get("rule") != "field" or "certificate" not in f:
            continue
        loc = detail["definition"]
        sel = detail["selection"]
        if (sel["record"], sel["field"]) != (info["record"], info["field"]):
            continue
        expect = "uint64_t" if info["width"] == "wide" else "uint32_t"
        if sel["result"] != expect or not sel["readonly"] or sel["pointer"] or sel["const"]:
            continue
        require(detail["values"] == info["measurement"]["values"]
                and sha256(expanded[slice(*loc)]) == detail["definition_sha256"], "incompatible getter")
        yield {"function": f["function"], "index": i, "symbol": f["symbol"],
               "attempt": {k: detail[k] for k in ("definition", "definition_sha256", "selection", "values")}}


def collect(inv, label, out):
    items = indexed(json.loads(inv.read_bytes()))
    units, prior, skipped = [], [], []
    for unit, names in items.values():
        obj = Path(unit["object"])
        table, jobs = proposals(obj, label, None)
        require("unavailable" not in table and table["sha256"] == unit["object_sha256"], f"unavailable {obj}")
        writes = [job for job in jobs if job[2].write is not None]
        if not writes:
            continue
        expanded = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
        require(sha256(expanded) == unit["input_sha256"], f"changed C input for {obj}")
        search = offsets(unit, expanded, (SET,)) if "gcc_info" in unit else {}
        folder = out / f"{label}{unit['entry']}"
        selected = []
        for name, start, plan in writes:
            try:
                if name not in names:
                    raise Unsupported("no inventoried definition")
                fn = names[name]
                if "certificate" in fn and fn["attempt"]["rule"] == "pointer set":
                    prior.append(dict(name=name, object=str(obj), rule="pointer set",
                                      theorem=fn["certificate"]["theorem"]))
                    continue
                info = select(expanded, definition(fn, search), name)
            except Unsupported as e:
                skipped.append(dict(name=name, object=str(obj), reason=str(e)))
                continue
            if not folder.exists():
                folder.mkdir()
                (folder / "unit.i").write_bytes(expanded)
            require(fn["symbol"]["offset"] == start, "different symbol offset")
            info["measurement"] = measure(folder / name, unit, expanded, info)
            info["machine"] = dict(start=start, lines=[bs.hex() for bs in plan.lines], value=plan.write,
                                   offset=plan.delta, size=plan.size, features=plan.cmov)
            info["getters"] = list(getter(unit, expanded, info))
            selected.append(info)
        if selected:
            row = {k: unit[k] for k in ("object", "object_sha256", "std", "input_sha256", "preprocess",
                                        "source", "source_sha256", "profile", "entry")}
            row.update(abi=table["abi"], id=folder.name, expansion=str(folder / "unit.i"), assignments=selected)
            units.append(row)
    require(units, f"no supported assignments in {inv}")
    return dict(inventory=str(inv), sha256=sha256(inv.read_bytes()), units=units, prior=prior, skipped=skipped)
