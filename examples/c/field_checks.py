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
import relay


def theorem_lines(text, goal):
    # Skip arguments (including implicit ones in braces) before looking
    # for the body of a generated theorem.
    match = re.search(r"\btheorem " + re.escape(goal) + r"(?=\(|:)", text)
    require(match is not None, f"missing theorem {goal}")
    pos = match.end()
    if text[pos] == "(":
        depth = 0
        for i in range(pos, len(text)):
            depth += (text[i] == "(") - (text[i] == ")")
            if not depth:
                pos = i + 1
                break
        require(not depth, f"unclosed arguments of {goal}")
    begin = text.index("{", pos)
    first = text.count("\n", 0, begin) + 1
    # Generated path proofs can nest branch blocks inside a theorem.
    depth = 0
    for pos in range(begin, len(text)):
        depth += (text[pos] == "{") - (text[pos] == "}")
        if depth == 0:
            break
    require(depth == 0, f"unclosed proof of {goal}")
    last = text.count("\n", 0, pos) + 1
    return range(first, last + 1)


def refuses(path, text, goal, *evidence, marker="Refl()"):
    """Require one error at each intended declaration and no other failure."""
    path.write_text(text)
    goals = (goal,) if isinstance(goal, str) else goal
    ranges = [theorem_lines(text, name) for name in goals]
    result = subprocess.run(["scripts/capped", HEATHER, "check", "--root", ".", "--cache", CACHE, path],
                            env={**os.environ, "CPU_SECONDS": "600"}, capture_output=True, text=True)
    errors = re.findall(rf"{re.escape(path.name)}:(\d+):\d+: error:", result.stderr)
    require(result.returncode == 1 and len(errors) == len(ranges)
            and all(int(line) in region for line, region in zip(errors, ranges))
            and result.stderr.count(": error:") == len(ranges) and marker in result.stderr
            and "out of steps" not in result.stderr and "exceeded its limit" not in result.stderr, result.stderr)
    # Some pretty printers retain the string delimiters around the
    # literal parts of an OrSay message, e.g. ("field offset ")12.
    # Match the entire message, including its interpolated quantities.
    plain = re.sub(r'\("([^"\n]*)"\)', r'\1', result.stderr)
    for part in evidence:
        require(part in result.stderr or part in plain, result.stderr)
    return re.findall(r": error: ([^\n]+)", result.stderr)


def linked(root, left, right):
    """Break just the last displacement. Leave both callees, caller source and symbol map alone."""
    src, expanded, exe = root / "caller.c", root / "caller.i", root / "caller"
    src.write_text("""typedef struct link Link;
typedef struct item Item;
extern Item *next(const Link *);
extern int count(const Item *);
int invoke(const Link *p) { return count(next(p)); }
int elsewhere(void) { return 0; }
int main(void) { return 0; }
""")
    cc = [os.environ.get("CLANG", "clang"), "-std=c17", "-O2"]
    subprocess.run([*cc, "-E", src, "-o", expanded], check=True)
    subprocess.run([*cc, expanded, root / "unit.o", "-o", exe], check=True)
    proof = follow.connect(left, right)
    source, receipt = relay.attach(proof, expanded, "invoke", exe, left[3], right[3])
    path = root / "linked.hthr"
    path.write_text(source)
    check(path, wire=root / "linked.k1", seconds=1200, arena_fuel=3_000_000_000)
    observed = receipt["link"]["start"]
    pos = observed["offset"] + len(bytes.fromhex(observed["bytes"])) - 4
    changed = bytearray(exe.read_bytes())
    changed[pos] ^= 1
    bad = root / "changed"
    bad.write_bytes(changed)
    altered, comparison = relay.attach(proof, expanded, "invoke", bad, left[3], right[3])
    require(receipt["link"]["jump"] ^ comparison["link"]["jump"] == 1, "wrong displacement control")
    refuses(root / "retargeted.hthr", altered, "linked", "plan.jump", "link.outer.address")
    print("Linked the two getters and rejected a change to just the tail jump.", flush=True)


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
    linked(root, left, right)


def conversions(tmp):
    """Add a proof after the inventory, and make sure it still requires the same build."""
    from conversions import extend, reopen

    root = tmp / "convert"
    root.mkdir()
    db, src, obj = root / "compile_commands.json", root / "returns.c", root / "returns.o"
    src.write_text("""typedef struct item Item;
struct item { int tag; long value; unsigned code; volatile unsigned status; };
int neg(const Item *p) { return -p->value; }
int narrow(const Item *p) { return p->code; }
int other(const Item *p) { return p->status; }
""")
    args = [os.environ.get("CLANG", "clang"), "-std=c17", "-O2", "-c", src.name, "-o", obj.name]
    subprocess.run(args, cwd=root, check=True)
    db.write_text(json.dumps([{"directory": str(root), "file": src.name, "arguments": args}]))
    unit, = audit.inventory(db, "returns")
    inventory = root / "inventory.json"
    inventory.write_text(json.dumps([unit]))
    extend(inventory, "neg", root / "signed")
    extend(root / "signed/inventory.json", "narrow", root / "unsigned")
    final, = json.loads((root / "unsigned/inventory.json").read_bytes())
    neg, narrow, volatile = final["definitions"]
    require([audit.status(f) for f in (neg, narrow)] == ["converted body"] * 2, final)
    require("certificate" not in volatile, volatile)
    try:
        extend(inventory, "other", root / "volatile")
    except ValueError as exc:
        require("unsigned 32-bit read" in str(exc), exc)
    else:
        raise AssertionError("treated a volatile read as an ordinary load")
    text = Path(neg["attempt"]["proof"]).read_text()
    require(text.count("return -p->value") == 1, "expected the original negation")
    refuses(root / "missing-minus.hthr", text.replace("return -p->value", "return p->value"), "checked")
    for path, message in [(src, "source_sha256"), (obj, "target or object")]:
        original = path.read_bytes()
        try:
            path.write_bytes(original + b"\n")
            reopen(unit, unit["definitions"][0])
        except ValueError as exc:
            require(message in str(exc), exc)
        else:
            raise AssertionError(f"failed to detect a change in {path}")
        finally:
            path.write_bytes(original)
    print("Checked two return conversions. Rejected a volatile read, lost negation and stale files.", flush=True)
