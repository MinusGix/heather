"""Try altered caller objects against unchanged sites and linked bytes."""

from pathlib import Path
import struct

from check import literal
from k1 import require
import object_tables
from record_image_checks import claims, run
import relocate


def changes(raw, linux, labels, length):
    table = (object_tables.elf if linux else object_tables.coff)(raw)
    records = relocate.records("linux" if linux else "windows", raw, table)
    step, symbol, kind = (24, 12, 8) if linux else (10, 4, 8)
    for i, (entry, name) in enumerate(zip(records, labels, strict=True)):
        address = table[8] + step * i
        idx = entry["symbol"]
        target = table[4] + idx * (24 if linux else 18)
        if linux or raw[target:target + 4] == bytes(4):
            pos, = struct.unpack_from("<I", raw, target if linux else target + 4)
            target = table[6] + pos
        require(raw[target:target + len(name)] == name, "expected symbol spelling at the chosen position")
        yield f"name{i}", target, f"Reloc::undefined(abi, @, interval, {idx}) = Some({literal(name)})"
        fields = f"Reloc::fields(abi, tables, @, 0, {length}, []) = Some(records)"
        for key, offset in [("offset", 0), ("kind", kind), ("slot", symbol)]:
            yield key + str(i), address + offset, fields
        if linux:
            yield f"addend{i}", address + 16, fields
        else:
            yield f"addend{i}", table[2] + entry["at"], f"@.slice({table[2]}, {length}) = Some(before)"


def rejected(out, report, labels):
    header = """import self::relocated;
import examples::c::two_calls::original;
import std::core::option;
import std::data::list::list;
import std::data::list::window;
import std::word;"""
    objects = {x["build"]: Path(x["path"]) for x in report["callers"]}
    names = [name.encode("ascii") for name in labels]
    groups, seen = [], set()
    for i, item in enumerate(report["libraries"]):
        ns = item["original"].removesuffix("::original")
        if ns not in seen:
            data = objects[item["caller"]].read_bytes()
            tests = changes(data, item["model"] == "lp64", names, item["routine"]["last"]["next"])
            groups.append(claims(ns, i, data, tests))
            seen.add(ns)
    total = run(out, "relocation", groups, header)
    print(f"  rejected {total} changes to caller objects with unchanged linked bytes")
    return total
