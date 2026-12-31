#!/usr/bin/env python3
"""Reconstruct four identifier property tables using just their additions since Unicode 15.0."""
import argparse
import hashlib
from pathlib import Path
import re
import sys

from source import DIRECTORY
import unicode_id as u

# Hash each upstream DerivedCoreProperties.txt and each full membership
# vector. Bit 0 denotes ID_Start and bit 1 denotes ID_Continue.
RELEASES = {
    "15.0.0": ("d367290bc0867e6b484c68370530bdd1a08b6b32404601b8c7accaf83e05628d",
               "b77787d26b3d8de861a707268ae8f3dab3208117dac642c11af86d07376d09c3"),
    "15.1.0": ("f55d0db69123431a7317868725b1fcbf1eab6b265d756d1bd7f0f6d9f9ee108b",
               "2e29e66da3c74de87b96dfcbd142146169a0dd3290a7c54ac94425fc3db2fa44"),
    "16.0.0": ("39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd",
               "10e200762bf1ac08a7f302b628f85aa57a283abffc9e6e8ddd4c4a4a93d4b987"),
    "17.0.0": (u.UPSTREAM, "18b3b3e58977f1c3d052b4d45eeef986d11fc8b87058aa0e0d4bfbc1a30bdce2"),
}
BASE, *CHANGES = RELEASES
SOURCE = DIRECTORY / "identifier-additions.txt"
OUTPUT = DIRECTORY / "identifier_additions.hthr"
HEADER = (f"# Unicode 15.0.0 to 17.0.0, DerivedCoreProperties.txt at unicode-org/unicodetools@{u.UCD}\n"
          "# © 2022–2025 Unicode®, Inc. See LICENSE-UNICODE. End points are inclusive.\n"
          "# First release in this comparison, newly admitted code points, properties added.\n")


def verify_vector(version, data):
    if len(data) != u.TOP or hashlib.sha256(data).hexdigest() != RELEASES[version][1]:
        raise ValueError(f"wrong {version} identifier memberships")


def vector(intervals):
    values = bytearray(u.TOP)
    for name, lo, hi in intervals:
        tag = 1 if name == "ID_Start" else 2
        for n in range(lo, hi):
            values[n] |= tag
    return bytes(values)


def original(version, raw):
    if hashlib.sha256(raw).hexdigest() != RELEASES[version][0]:
        raise ValueError(f"expected {version}/DerivedCoreProperties.txt at {u.UCD}")
    data = vector(u.intervals(u.property_rows(raw), ""))
    verify_vector(version, data)
    return data


def added(old, new):
    """Require disjoint additions. A removal or a promotion needs a new proof."""
    lo, last = 0, 0
    for n, (a, b) in enumerate(zip(old + b"\0", new + b"\0", strict=True)):
        if a != b and (a != 0 or b not in (2, 3)):
            raise ValueError(f"expected new identifiers, found {a} to {b} at U+{n:04X}")
        tag = b if a != b else 0
        if last != tag:
            if last:
                yield u.Span(lo, n, last == 3)
            lo, last = n, tag


def extract(root):
    previous = None
    lines = []
    for version in RELEASES:
        raw = (root / version / "DerivedCoreProperties.txt").read_bytes()
        current = original(version, raw)
        if previous is not None:
            for s in added(previous, current):
                prop = "ID_Start ID_Continue" if s.starts else "ID_Continue"
                lines.append(f"{version} {s.lo:04X}..{s.hi - 1:04X} {prop}\n")
        previous = current
    return HEADER + "".join(lines)


def intervals(text):
    if not text.startswith(HEADER):
        raise ValueError("missing Unicode additions header")
    rows = {v: [] for v in CHANGES}
    for line in text[len(HEADER):].splitlines():
        m = re.fullmatch(r"(\d+\.\d+\.\d+) ([0-9A-F]{4,6})\.\.([0-9A-F]{4,6}) (ID_Start )?ID_Continue", line)
        if not m or m[1] not in rows:
            raise ValueError(f"bad identifier additions row {line}")
        lo, hi = int(m[2], 16), int(m[3], 16) + 1
        column = rows[m[1]]
        if not (0 <= lo < hi <= u.TOP and (not column or column[-1].hi <= lo)):
            raise ValueError(f"bad additions interval {line}")
        column.append(u.Span(lo, hi, bool(m[4])))
    return rows


def reconstruct(rows):
    # Removing the additions in reverse chronological order checks both
    # bits for every point and prevents double counting between releases.
    data = bytearray(vector(u.intervals(u.pinned())))
    out = {}
    for version in reversed(RELEASES):
        verify_vector(version, data)
        out[version] = bytes(data)
        for s in rows.get(version, []):
            if data[s.lo:s.hi] != bytes([3 if s.starts else 2]) * (s.hi - s.lo):
                raise ValueError(f"unexpected properties added at U+{s.lo:04X}")
            data[s.lo:s.hi] = bytes(s.hi - s.lo)
    return out


def generate(rows):
    parts = []
    for version, spans in rows.items():
        prefix = "new_" + version.replace(".", "_") + "_"
        section = u.tree(spans, prefix)
        if u.emitted(section + "\n}", prefix) != spans:
            raise ValueError(f"{version} additions changed during emission")
        parts.append(section)
    return ("// Unicode 15.0.0 through 17.0.0. Regenerate with scripts/ecma-import/unicode_updates.py --write.\n"
            "// © 2022–2025 Unicode®, Inc. See identifier-additions.txt and LICENSE-UNICODE.\n"
            "import self::identifier_ranges;\n\n"
            "namespace UnicodeID {\n" + "\n\n".join(parts) + "\n}\n")


def predictions(values, rules):
    # The two parts of the observed packet are independent. A grammar
    # terminal sets an acceptance bit without editing the property bits.
    data = bytearray(values.translate(bytes([0, 5, 10, 15]) + bytes(range(4, 256))))
    for i, rule in enumerate(rules):
        for n in rule.extras:
            data[n] |= 1 << i
    return bytes(data)


def profiles(vectors):
    import identifier_editions as e

    out = {}
    for path in e.PINS:
        rules = e.rules(e.snapshot(path), path in e.EARLIER)
        edition = path.stem.removeprefix("identifier-")
        for version in RELEASES:
            key = predictions(vectors[version], rules)
            out.setdefault(key, {}).setdefault(version, []).append(edition)
    return out


def compare(vectors, text):
    import sweep_observations

    observed = sweep_observations.profiles(sweep_observations.read(text))
    expected = profiles(vectors)
    misses = 0
    for column, names in observed.items():
        print(", ".join(names))
        if column not in expected:
            print("  No combination of these grammar rules and Unicode releases matches every point.")
            misses += 1
        for version, editions in expected.get(column, {}).items():
            print(f"  All {u.TOP:,} points match Unicode {version} with identifier rules from " + ", ".join(editions))
    return misses


def main():
    from translate import verify

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ucd", type=Path, help="ucd directory containing <version>/DerivedCoreProperties.txt")
    parser.add_argument("--write", action="store_true", help="regenerate the additions and their Heather trees")
    parser.add_argument("--compare", type=Path, help="look for exact matches for a saved identifier sweep")
    args = parser.parse_args()
    text = extract(args.ucd) if args.ucd else SOURCE.read_text(encoding="utf-8")
    rows = intervals(text)
    vectors = reconstruct(rows)
    files = {SOURCE: text, OUTPUT: generate(rows)}
    if args.write:
        for path, body in files.items():
            path.write_text(body, encoding="utf-8")
    verify(files)
    for version in RELEASES:
        data = vectors[version]
        starts = data.count(3)
        print(f"Unicode {version}  ID_Start {starts:,}  ID_Continue {starts + data.count(2):,}")
    if args.compare and compare(vectors, args.compare.read_text(encoding="utf-8")):
        sys.exit("Unexplained identifier readings above.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
