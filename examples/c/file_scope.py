"""Locate file-scope declarations in an expansion before choosing a function.

A line break alone cannot separate a function from its qualifiers, or
tell whether a typedef came from inside a different function. These are
selection checks. Heather still reads each of the supplied intervals.
"""

from functools import lru_cache
import re

from compile_commands import Unsupported

PREFIX = re.compile(rb'''(?mx)
    ^\#.* | "(?:[^"\\\n]|\\.)*" | '(?:[^'\\\n]|\\.)*'
  | <% | %> | [^\s;{}()[\]"'\\<>%]+ | \S
''')


@lru_cache(maxsize=1)
def index(data, pattern):
    """Scan one unit once, including when listing many candidate functions."""
    closing = {b"(": b")", b"{": b"}", b"[": b"]"}
    stack, starts, aliases = [], set(), {}
    boundary = True
    for match in PREFIX.finditer(data):
        token = match[0]
        if token.startswith(b"#"):
            continue
        if token in (b'"', b"'", b"\\", b"<%", b"%>"):
            return starts, aliases, (match.start(), "unsupported token")
        if boundary:
            starts.add(match.start())
            decl = pattern.match(data, match.start())
            if decl:
                aliases.setdefault(decl["name"], []).append(decl)
        if token in closing:
            stack.append(closing[token])
        if token in closing.values() and (not stack or stack.pop() != token):
            return starts, aliases, (match.start(), "unbalanced input")
        boundary = not stack and token in (b";", b"}")
    if boundary:
        starts.add(len(data))
    return starts, aliases, None


def preceding(data, start, pattern, needed):
    """Follow alias names back to earlier declarations in the same file scope."""
    starts, aliases, error = index(data, pattern)
    if error and error[0] < start:
        raise Unsupported(f"{error[1]} at byte {error[0]}")
    if start not in starts:
        raise Unsupported(f"no file-scope declaration boundary at byte {start}")
    found = {}
    pending = set(needed)
    while pending:
        name = pending.pop()
        if name in found:
            continue
        choices = [d for d in aliases.get(name, ()) if d.end() <= start]
        if not choices:
            continue
        if len(choices) != 1:
            raise Unsupported(f"ambiguous earlier typedef for {name.decode()}")
        decl, = choices
        found[name] = decl
        pending.update(decl["base"].split())
    return sorted(found.values(), key=lambda d: d.start())
