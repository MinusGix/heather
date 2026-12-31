#!/usr/bin/env python3
"""Extract Unicode identifier properties and emit a checked interval tree."""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import sys

from source import DIRECTORY

UCD = "243a758f24ad7d9a900235c580d3ac97de8668e8"
UPSTREAM = "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08"
PIN = "91c5850b2be7d5b8dbc160f50aa399f50a030f2a17a67632b04f50655b58f218"
SOURCE = DIRECTORY / "identifier-unicode.txt"
OUTPUT = DIRECTORY / "identifier_unicode.hthr"
HEADER = (f"# DerivedCoreProperties-17.0.0.txt from unicode-org/unicodetools@{UCD}\n"
          "# © 2025 Unicode®, Inc. See LICENSE-UNICODE. Source lines with comments removed.\n")
PROPERTIES = ("ID_Start", "ID_Continue")
TOP = 0x110000


def extract(data):
    if hashlib.sha256(data).hexdigest() != UPSTREAM:
        raise ValueError(f"expected Unicode 17.0.0 DerivedCoreProperties.txt at {UCD}")
    return HEADER + property_rows(data)


def property_rows(data):
    rows = []
    for line, raw in enumerate(data.decode("utf-8").splitlines(), 1):
        code, sep, prop = raw.partition("#")[0].partition(";")
        if sep and prop.strip() in PROPERTIES:
            rows.append(f"{line} {code.strip()} ; {prop.strip()}\n")
    return "".join(rows)


def pinned():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("identifier Unicode data differs from pinned excerpt")
    return data.decode("utf-8")


def intervals(text, header=HEADER):
    if not text.startswith(header):
        raise ValueError("missing identifier data version")
    last, prev = 0, {prop: 0 for prop in PROPERTIES}
    for row in text[len(header):].splitlines():
        m = re.fullmatch(r"([1-9][0-9]*) ([0-9A-F]{4,6})(?:\.\.([0-9A-F]{4,6}))? ; (ID_Start|ID_Continue)", row)
        if not m or int(m[1]) <= last:
            raise ValueError(f"bad Unicode source location or interval: {row}")
        last = int(m[1])
        lo, hi, prop = int(m[2], 16), int(m[3] or m[2], 16) + 1, m[4]
        if not (prev[prop] <= lo < hi <= TOP and (hi <= 0xd800 or 0xe000 <= lo)):
            raise ValueError(f"overlapping, reversed or non-scalar interval: {row}")
        prev[prop] = hi
        yield prop, lo, hi


@dataclass(frozen=True)
class Span:
    lo: int
    hi: int
    starts: bool


def runs(text):
    # Sweep the boundaries. A property can change at the same point as
    # the other property or have two adjacent ranges of its own.
    cuts = {}
    for prop, lo, hi in intervals(text):
        bit = 1 if prop == "ID_Start" else 2
        for n in (lo, hi):
            cuts[n] = cuts.get(n, 0) ^ bit
    flags, start = 0, 0
    out = []
    for n, change in sorted(cuts.items()):
        if not change:
            continue
        if flags == 1:
            raise ValueError(f"ID_Start outside ID_Continue at U+{start:04X}")
        if flags:
            out.append(Span(start, n, flags == 3))
        flags ^= change
        start = n
    if flags or not any(s.starts for s in out):
        raise ValueError("incomplete ID_Start or ID_Continue ranges")
    return out


def check(text, spans):
    # Independent of the sweep. Expand each original property and
    # compare every code point, including the gaps between ranges.
    for prop in PROPERTIES:
        expected, found = bytearray(TOP), bytearray(TOP)
        for name, lo, hi in intervals(text):
            if name == prop:
                expected[lo:hi] = b"\1" * (hi - lo)
        for s in spans:
            if prop == "ID_Continue" or s.starts:
                found[s.lo:s.hi] = b"\1" * (s.hi - s.lo)
        if expected != found:
            wrong = next(i for i in range(TOP) if expected[i] != found[i])
            raise ValueError(f"{prop} differs at U+{wrong:04X}")


def split(spans):
    return [s for s in spans if s.hi <= 0xd800], [s for s in spans if s.lo >= 0xe000]


def locate(spans, n):
    """Suggest the interval proof arguments for a code point, even in a gap."""
    if not 0 <= n < TOP:
        raise ValueError("outside Unicode code space")
    if 0xd800 <= n < 0xe000:
        return [], 0xd800, 0xe000, False, False
    high = n >= 0xe000
    path = [high]
    rows = split(spans)[high]
    lo, hi = (0xe000, TOP) if high else (0, 0xd800)
    while rows:
        i = len(rows) // 2
        s = rows[i]
        if s.lo <= n < s.hi:
            return path, s.lo, s.hi, s.starts, True
        path.append(n >= s.hi)
        if path[-1]:
            rows, lo = rows[i + 1:], s.hi
        else:
            rows, hi = rows[:i], s.lo
    return path, lo, hi, False, False


def arguments(spans, n):
    path, lo, hi, starts, part = locate(spans, n)
    return f"{path}, ⟨{lo:#x}, {hi:#x}, {starts}, {part}⟩, {n:#x}".lower()


def emitted(code, prefix=""):
    """Read the serialized tree back in order, following each helper once."""
    blocks = {}
    name, number = re.escape(prefix) + r"part_[0-9]+_[0-9a-f]+", r"0x[0-9a-f]+"
    header = re.compile(rf"priv fn ({name}) → Table\({number}, {number}\) \{{ ([^{{}}]+) \}}")
    step = re.compile(rf"gap\(\)|({name})|span\(({number}), ({number}), (true|false), ")

    def take(key):
        if key not in blocks:
            raise ValueError(f"unknown or repeated Unicode subtree {key}")
        return blocks.pop(key)

    def read(body):
        m = step.match(body)
        if not m:
            raise ValueError("bad subtree in emitted Unicode data")
        rest = body[m.end():]
        if m[1]:
            return take(m[1]), rest
        if not m[2]:
            return [], rest
        middle = Span(int(m[2], 16), int(m[3], 16), m[4] == "true")
        left, rest = read(rest)
        if not rest.startswith(", "):
            raise ValueError("missing upper subtree")
        right, rest = read(rest[2:])
        if not rest.startswith(")"):
            raise ValueError("unterminated Unicode interval")
        return [*left, middle, *right], rest[1:]

    body = " ".join(code.split("namespace UnicodeID {", 1)[-1].split())
    while m := header.match(body):
        rows, rest = read(m[2])
        if rest or m[1] in blocks:
            raise ValueError("bad Unicode subtree definition")
        blocks[m[1]] = rows
        body = body[m.end():].lstrip()
    main = re.fullmatch(rf"fn {re.escape(prefix)}data → Properties \{{ ⟨({name}), ({name})⟩ \}} \}}", body)
    if not main:
        raise ValueError("missing Unicode tree roots")
    rows = take(main[1]) + take(main[2])
    if blocks:
        raise ValueError("unused Unicode subtree")
    return rows


def tree(spans, prefix=""):
    parts = []

    def nest(t):
        return t.replace("\n", "\n    ")

    def subtree(rows, lo, hi, depth):
        if not rows:
            return "gap()"
        i = len(rows) // 2
        s = rows[i]
        left = subtree(rows[:i], lo, s.lo, depth + 1)
        right = subtree(rows[i + 1:], s.hi, hi, depth + 1)
        head = f"span({s.lo:#x}, {s.hi:#x}, {str(s.starts).lower()}"
        term = f"{head}, {left}, {right})"
        if len(term) > 104 or "\n" in term:
            term = f"{head},\n    {nest(left)},\n    {nest(right)})"
        if depth % 2 or depth > 6:
            return term
        name = f"{prefix}part_{depth}_{lo:x}"
        head = f"    priv fn {name} → Table({lo:#x}, {hi:#x})"
        body = f"{head} {{ {term} }}"
        if len(body) > 120 or "\n" in term:
            body = f"{head} {{\n        " + term.replace("\n", "\n        ") + "\n    }"
        parts.append(body)
        return name

    low, high = split(spans)
    below = subtree(low, 0, 0xd800, 0)
    above = subtree(high, 0xe000, TOP, 0)
    parts.append(f"    fn {prefix}data → Properties {{ ⟨{below}, {above}⟩ }}")
    return "\n\n".join(parts)


def generate(text):
    spans = runs(text)
    code = ("// Unicode 17.0.0, DerivedCoreProperties.txt. See identifier-unicode.txt and LICENSE-UNICODE.\n"
            "// © 2025 Unicode®, Inc. Regenerate with scripts/ecma-import/unicode_id.py --write.\n"
            "import self::identifier_ranges;\n\n"
            "namespace UnicodeID {\n" + tree(spans) + "\n}\n")
    printed = emitted(code)
    if printed != spans:
        raise ValueError("Unicode intervals changed during emission")
    check(text, printed)
    return code


def point(s):
    if not re.fullmatch(r"U\+[0-9A-Fa-f]{4,6}", s) or int(s[2:], 16) >= TOP:
        raise argparse.ArgumentTypeError("expected U+0000 through U+10FFFF")
    return int(s[2:], 16)


def main():
    from translate import verify

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unicode", type=Path, help="Unicode 17.0.0 DerivedCoreProperties.txt")
    parser.add_argument("--write", action="store_true", help="regenerate the excerpt and tree")
    parser.add_argument("--point", type=point, action="append", default=[], metavar="U+HHHH",
                        help="print the Unicode interval and its Heather proof term")
    args = parser.parse_args()
    try:
        text = extract(args.unicode.read_bytes()) if args.unicode else pinned()
        if hashlib.sha256(text.encode("utf-8")).hexdigest() != PIN:
            raise ValueError("wrong identifier property extraction")
        files = {SOURCE: text, OUTPUT: generate(text)}
        if args.write:
            for path, body in files.items():
                path.write_text(body, encoding="utf-8")
        verify(files)
        spans = runs(text)
        print(f"Unicode 17.0.0. {len(spans)} intervals agree on all {TOP} code points.")
        for n in args.point:
            _, lo, hi, start, part = locate(spans, n)
            print(f"U+{n:04X} in U+{lo:04X}..U+{hi - 1:04X}. ID_Start={start}, ID_Continue={part}.")
            print(f"UnicodeID::both(UnicodeID::data, {arguments(spans, n)})")
    except (OSError, ValueError) as e:
        print(e, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
