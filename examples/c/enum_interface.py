"""Find the exact libuv declarations needed by the two enum clients.

The selected declarations can stand on their own. A pointer client
does not need a definition of uv_handle_s. Keep every source interval.
"""

from pathlib import Path
import re

from accessors import ID
from read import Unsupported, sha256


GETTER = "uv_handle_get_type"
CALLERS = ("above", "above_as_int")
INTERFACE = {
    "enumeration": re.compile(rb"\btypedef\s+enum\s*\{[^{};#]*\}\s*uv_handle_type\s*;"),
    "declaration": re.compile(rb"\btypedef\s+struct\s+uv_handle_s\s+uv_handle_t\s*;"),
    "prototype": re.compile(rb"\buv_handle_type\s+uv_handle_get_type\s*\([^(){};#]*\)\s*;"),
}
CLIENT = re.compile(rb"^[ \t]*(?P<body>int\s+(?P<name>" + ID +
                    rb")\s*\([^(){};#]*\)\s*\{\s*return\b[^;{}#]*;\s*\})", re.M)


def select(path):
    src = path.read_bytes()
    intervals = {}
    for key, pattern in INTERFACE.items():
        matches = list(pattern.finditer(src))
        if len(matches) != 1:
            raise Unsupported(f"expected one {key} in {path}")
        intervals[key] = list(matches[0].span())
    for name in CALLERS:
        matches = [m for m in CLIENT.finditer(src) if m["name"] == name.encode()]
        if len(matches) != 1:
            raise Unsupported(f"expected one definition of {name} in {path}")
        intervals[name] = list(matches[0].span("body"))
    pieces = {k: src[slice(*span)] for k, span in intervals.items()}
    record = {"path": str(path.resolve()), "sha256": sha256(src), "intervals": intervals,
              "digests": {k: sha256(v) for k, v in pieces.items()}}
    return pieces, record


def isolate(path):
    pieces, record = select(path)
    return b"".join(part + b"\n" for part in pieces.values()), record


def load(profile):
    path = Path(profile["source"])
    parts, record = select(path)
    if record["sha256"] != profile["source_sha256"]:
        raise Unsupported(f"stale caller input {path}")
    if "selected" in profile:
        data, origin = isolate(Path(profile["selected"]["path"]))
        if profile["selected"] != origin or data != path.read_bytes():
            raise Unsupported(f"selected declarations changed for {path}")
    return parts, record
