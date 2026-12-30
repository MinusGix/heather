"""Positive and negative controls for field certificates and two successive calls."""

import json
import os
from pathlib import Path
import re
import struct
import subprocess

import audit
from check import bytes_term
import fields
import follow
from k1 import CACHE, HEATHER, check, require
from object_tables import elf


def refuses(path, text, goal):
    """Require a failed proof at the intended declaration, not a failure to build the test."""
    path.write_text(text)
    line = next(i for i, s in enumerate(text.splitlines(), 1) if f"theorem {goal}:" in s)
    result = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, path],
                            env={**os.environ, "CPU_SECONDS": "600"}, capture_output=True, text=True)
    require(result.returncode == 1 and re.search(rf"{path.name}:{line}:\d+: error:", result.stderr)
            and result.stderr.count(": error:") == 1 and "out of steps" not in result.stderr, result.stderr)


def exercise(tmp):
    root = tmp / "fields"
    root.mkdir()
    db, src = root / "compile_commands.json", root / "field.c"
    src.write_text("""typedef struct link Link;
typedef struct item Item;
struct link { int tag; Item *child; };
struct item { char tag[132]; int value; volatile int ticks; };
Item *next(const Link *p) { return p->child; }
int count(const Item *p) { return p->value; }
int *address(Item *p) { return &p->value; }
int timer(const Item *p) { return p->ticks; }
extern int elsewhere(void);
int caller(void) { return elsewhere(); }
""")
    args = [os.environ.get("CLANG", "clang"), "-std=c17", "-O2", "-c", src.name, "-o", "unit.o"]
    subprocess.run(args, cwd=root, check=True)
    db.write_text(json.dumps([{"directory": str(root), "file": src.name, "arguments": args}]))
    u, = audit.inventory(db, "fields", lambda unit, tree, data: fields.prove(root, unit, data))
    first, scalar, address, timer, other = u["definitions"]
    require([audit.status(f) for f in (first, scalar, address)] == ["field body"] * 3, u)
    require(audit.status(timer) == "outside field rule" and "attempt" not in other, u)
    require(scalar["attempt"]["values"] == [140, 4, 132, 4, 4, 1, 4], u)
    inventory = root / "inventory.json"
    inventory.write_text(json.dumps([u]))
    left = follow.load(inventory, "next", "Enter")
    right = follow.load(inventory, "count", "Leave")
    pair = root / "pair.hthr"
    pair.write_text(follow.connect(left, right))
    check(pair, wire=root / "pair.k1", seconds=1200, arena_fuel=3_000_000_000)
    try:
        follow.connect(right, left)
    except ValueError as error:
        require("read a pointer" in str(error), error)
    else:
        raise AssertionError("used a scalar as a pointer into a record")

    # Shift the instruction's displacement, leaving the entire input and
    # the measured offset alone. The named code no longer matches.
    path = Path(scalar["attempt"]["proof"])
    text = path.read_text()
    before = r"\x8b\x87\x84\x00\x00\x00\xc3"
    require(text.count(before) == 1, "expected a four-byte load at 132")
    # Test the single definition, so the failing declaration is unambiguous.
    one = fields.IMPORTS + right[0]
    refuses(root / "offset.hthr", one.replace(before, before.replace("x84", "x80")), "contents")

    # Move the only text relocation into the end of the untouched function.
    # The source, instructions, symbols and all table addresses still match.
    data = (root / "unit.o").read_bytes()
    *_, rel, count = elf(data)
    require(count == 1, "expected one text relocation")
    edited = bytearray(data)
    struct.pack_into("<Q", edited, rel, scalar["symbol"]["offset"] + scalar["symbol"]["size"] - 1)
    patch = one.replace(bytes_term("object", data), bytes_term("object", edited))
    refuses(root / "overlap.hthr", patch, "relocations")
    print("Field checks passed. Refused volatile, a wrong displacement and an overlapping relocation.", flush=True)
