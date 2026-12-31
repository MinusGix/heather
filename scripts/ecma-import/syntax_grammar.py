"""Check a selected family of syntactic productions against ecmarkup or ESMeta."""
from html import unescape
import re


def definitions(lines, shapes, definition):
    found = {}
    origins = {}
    current = None
    for number, raw in lines:
        line = " ".join(raw.split())
        if not line or line.startswith("//"):
            continue
        if m := re.match(r"([A-Za-z][A-Za-z0-9]*)(?:\[.*?\])? :+", line):
            current = None
            if (node := m[1]) in shapes:
                if line != definition(node) or node in found:
                    raise ValueError(f"duplicate or changed definition of {node}")
                current = node
                found[node] = []
                origins[node] = [number]
        elif current:
            found[current].append(line)
            origins[current].append(number)
    for node, expected in shapes.items():
        if tuple(found.get(node, ())) != expected:
            raise ValueError(f"{node}: missing or changed grammar alternatives")
    return origins


def source(text, shapes, definition):
    """Select complete grammar blocks so an omitted alternative cannot become a default."""
    blocks = []
    lines = []
    wanted = re.compile(r"^ *(?:" + "|".join(shapes) + r")(?:\[.*?\])? :", re.M)
    for match in re.finditer(r'<emu-grammar type="definition">(.+?)</emu-grammar>', text, re.S):
        if wanted.search(match[1]):
            blocks.append(match[0])
            start = 1 + text.count("\n", 0, match.start(1))
            lines.extend(enumerate(unescape(match[1]).splitlines(), start))
    return blocks, definitions(lines, shapes, definition)


def code_points(text, *kinds):
    """Names and values from ECMA-262’s tables of lexical input elements."""
    from source import table

    result = {}
    for kind in kinds:
        rows = table(text, f"table-{kind}-code-points")
        for row in re.findall(r"<tr>(.*?)</tr>", rows, re.S):
            if "<td>" not in row:
                continue
            values = re.findall(r"<td>\s*(.*?)\s*</td>", row, re.S)
            if len(values) != 3 or unescape(values[2]) in result:
                raise ValueError("unexpected whitespace table row")
            result[unescape(values[2])] = values[0]
    return result
