"""Explain rejected selections in the exact bytes given to Clang."""

import re

from compile_commands import Unsupported


def offset(node):
    pos = node.get("loc") or node.get("range", {}).get("begin", {})
    return pos.get("expansionLoc", pos).get("offset")


class Obstacle(Unsupported):
    """Keep the short inventory reason. A named load also has room for context."""

    def __init__(self, reason, at=None, path=()):
        super().__init__(reason)
        self.at = at
        self.path = path

    @classmethod
    def snapshot(cls, error):
        # A traceback would retain the failed attempt's entire syntax tree.
        if isinstance(error, cls):
            return cls(str(error), error.at, error.path)
        return cls(str(error))

    @classmethod
    def through(cls, ref, name, error):
        # A declaration without a body has no definition offset. Show the
        # reference that actually required a definition in that case.
        inner = cls.snapshot(error)
        at = inner.at if inner.at is not None else offset(ref)
        return cls(str(inner), at, (name, *inner.path))


class Attempts(Unsupported):
    """Keep independent obstacles even when none of the readers succeeded."""

    def __init__(self, errors):
        self.errors = errors
        super().__init__("\n".join(f"{mode}: {error}" for mode, error in errors))


def refuse(node, reason):
    at = offset(node)
    where = f"byte {at}" if at is not None else "translation unit"
    raise Obstacle(f"{where} ({node.get('kind', 'missing node')}): {reason}", at)


def excerpt(data, at):
    """One bounded excerpt. The column counts bytes in the expanded line."""
    begin = data.rfind(b"\n", 0, at) + 1
    end = data.find(b"\n", at)
    end = len(data) if end == -1 else end
    line = data.count(b"\n", 0, begin) + 1
    left = max(begin, at - 54)
    right = min(end, left + 140)
    text = data[left:right].rstrip(b"\r").decode(errors="replace")
    text = ("…" if left > begin else "") + text + ("…" if right < end else "")
    place = f"expanded line {line}, byte column {at - begin + 1}"

    # A GNU line marker is a hint supplied by preprocessing. Quote the
    # filename as written. Never open it or claim a source macro column.
    mark = data.rfind(b"\n#", 0, begin)
    if mark != -1 or data.startswith(b"#"):
        end = data.find(b"\n", mark + 1, begin)
        if end != -1:
            marker = re.fullmatch(rb'#[ \t]+([0-9]{1,10})[ \t]+"((?:[^"\\]|\\.)*)"(?:[ \t]+[1-4])*[ \t]*\r?',
                                  data[mark + 1:end])
            if marker:
                filename = marker[2].decode(errors="replace")
                presumed = int(marker[1]) + data.count(b"\n", end + 1, begin)
                place += f" (line marker {filename!r}, line {presumed})"
    return f"{place}\n    {text!r}"


def explain(error, name, data):
    if isinstance(error, Attempts):
        # The three readers often stop at the same function declaration.
        sites = {(e.at, e.path) for _, e in error.errors}
        if len(sites) != 1:
            return "\n".join(f"{mode}: {explain(e, name, data)}" for mode, e in error.errors)
        at, path = sites.pop()
        error = Obstacle(str(error), at, path)
    if not isinstance(error, Obstacle):
        return str(error)
    lines = [str(error)]
    if error.path:
        lines.append("  call path " + " -> ".join((name, *error.path)))
    if error.at is not None and 0 <= error.at < len(data):
        lines.append("  " + excerpt(data, error.at))
    return "\n".join(lines)
