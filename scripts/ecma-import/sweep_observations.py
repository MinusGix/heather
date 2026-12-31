"""Observe ID_Start, ID_Continue and braced escapes through the full code space."""
from dataclasses import dataclass
import json
import subprocess

import shell_probes
from unicode_id import TOP

CHUNK = 0x2000
FORMAT = "braced-6-identifier-and-unicode-v1"


@dataclass(frozen=True)
class Block:
    lo: int
    hi: int

    def input(self):
        return self.lo, self.hi


def blocks():
    return [Block(lo, min(lo + CHUNK, TOP)) for lo in range(0, TOP, CHUNK)]


def decode(block, rows):
    if not isinstance(rows, list) or not rows or not isinstance(rows[0], list) or rows[0][:1] != [block.lo]:
        raise ValueError("a sweep must start at the requested point")
    last, previous = block.lo - 1, None
    for row in rows:
        if (not isinstance(row, list) or len(row) != 2 or any(type(n) is not int for n in row)
                or not last < row[0] < block.hi or not 0 <= row[1] < 16 or row[1] == previous):
            raise ValueError(f"invalid run in {block}")
        last, previous = row
    out = bytearray()
    for (lo, tag), (hi, _) in zip(rows, rows[1:] + [[block.hi, 0]], strict=True):
        out.extend(bytes([tag]) * (hi - lo))
    return out


def expand(samples):
    if not isinstance(samples, dict) or not samples:
        raise ValueError("expected at least one identifier sweep")
    out = {}
    for engine, rows in samples.items():
        if not isinstance(engine, str) or not engine or not isinstance(rows, list) or len(rows) != len(blocks()):
            raise ValueError("incomplete identifier sweep")
        out[engine] = b"".join(decode(block, row) for block, row in zip(blocks(), rows, strict=True))
    return out


def shell(engine, prefix, inputs, decode_row):
    def visit(block):
        try:
            row, = shell_probes.observe(engine, prefix, [block], lambda r: r)
        except subprocess.TimeoutExpired:
            if block.hi - block.lo <= 512:
                raise
            middle = (block.lo + block.hi) // 2
            left, right = visit(Block(block.lo, middle)), visit(Block(middle, block.hi))
            row = left + (right[1:] if left[-1][1] == right[0][1] else right)
        decode(block, row)
        return row

    observed = [decode_row(visit(block)) for block in inputs]
    print(f"Completed {engine} over {TOP:,} code points.", flush=True)
    return observed


def profiles(samples):
    """The same answers can be certified once for multiple engines."""
    groups = {}
    for engine, column in samples.items():
        if (not isinstance(engine, str) or not engine or not isinstance(column, bytes) or len(column) != TOP
                or max(column) > 15):
            raise ValueError("bad identifier observations")
        groups.setdefault(column, []).append(engine)
    if not groups:
        raise ValueError("expected at least one observation")
    return groups


def encode(samples):
    groups = profiles(samples)
    lines = [FORMAT, json.dumps(list(groups.values()))]
    previous = None
    for lo, tags in enumerate(zip(*groups, strict=True)):
        if tags != previous:
            lines.append(f"{lo:06X} " + "".join(f"{tag:X}" for tag in tags))
            previous = tags
    return "\n".join([*lines, f"{TOP:06X} -", ""])


def read(text):
    """Recover full observations independently of the model and its Unicode table."""
    lines = text.splitlines()
    if len(lines) < 4 or lines[0] != FORMAT or lines[-1] != f"{TOP:06X} -":
        raise ValueError("incomplete identifier sweep or wrong format")
    groups = json.loads(lines[1])
    if (not isinstance(groups, list) or not groups or any(not isinstance(g, list) or not g for g in groups)
            or any(not isinstance(name, str) or not name for g in groups for name in g)):
        raise ValueError("missing engine names")
    runs = [[] for _ in groups]
    for line in lines[2:-1]:
        point, flags = line.split()
        for tag, column in zip(flags, runs, strict=True):
            column.append([int(point, 16), int(tag, 16)])
    # Individual columns may repeat at a boundary belonging to a different engine.
    result = {}
    for names, column in zip(groups, runs, strict=True):
        rows = [row for i, row in enumerate(column) if i == 0 or row[1] != column[i - 1][1]]
        values = bytes(decode(Block(0, TOP), rows))
        for name in names:
            if name in result:
                raise ValueError("duplicate identifier engine")
            result[name] = values
    if encode(result) != text:
        raise ValueError("noncanonical identifier sweep")
    return result


def inputs(args):
    if args.read:
        if args.write or args.engine or args.chromium or args.firefox:
            raise ValueError("choose saved observations or live engines")
        return read(args.read.read_text(encoding="utf-8"))
    samples = shell_probes.collect(args, "sweep", blocks(), lambda row: row, observe_shell=shell)
    result = expand(samples)
    if args.write:
        args.write.write_text(encode(result), encoding="utf-8")
    return result
