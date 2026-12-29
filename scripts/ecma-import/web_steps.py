"""Read the explicit ordered lists in selected WHATWG algorithms."""
import re

from web_source import plain


def region(source, anchor, end):
    """Return inclusive line numbers and the complete anchored fragment."""
    if source.count(anchor) != 1:
        raise ValueError(f"expected one occurrence of {anchor}")
    i = source.index(anchor)
    j = source.index(end, i + len(anchor))
    return [source.count("\n", 0, i) + 1, source.count("\n", 0, j) + 1], source[i:j]


def require(actual, expected, label):
    if actual != expected:
        raise ValueError(f"unexpected {label}: {actual!r}")


def steps(block):
    """Keep the step address as well as its text. A moved 'otherwise' matters.

    The supported source uses <ol> with optional </li>, one nested list
    at the end of a step and no text after that list. Retain switch tables
    in their enclosing step. Notes are checked along with the step text.
    """
    block = re.sub(r"<!--.*?-->", "", block, flags=re.S)
    items = {}
    path = []
    current = None
    open_items = []
    parts = re.split(r"(</?ol(?: [^>]*)?>|</?li>)", block)
    if plain(parts[0]):
        raise ValueError("unexpected content before the list")
    for tag, raw in zip(parts[1::2], parts[2::2], strict=True):
        value = plain(raw)
        if tag == "<li>":
            if not path or not value:
                raise ValueError("expected a nonempty list item")
            open_items[-1] = True
            path[-1] += 1
            current = ".".join(map(str, path))
            if current in items:
                raise ValueError("duplicate list address")
            items[current] = value
            continue
        if value:
            raise ValueError(f"unexpected text after {tag}: {value}")
        if tag.startswith("<ol"):
            if (path or items) and not current:
                raise ValueError("unexpected nested list")
            path.append(0)
            open_items.append(False)
        elif tag == "</ol>":
            if not path or not path.pop():
                raise ValueError("empty or unexpected end of list")
            open_items.pop()
        elif not open_items or not open_items[-1]:
            raise ValueError("unexpected end of item")
        else:
            open_items[-1] = False
        current = None
    if path or not items:
        raise ValueError("incomplete ordered list")
    return items


def algorithm(source, anchor, end):
    lines, raw = region(source, anchor, end)
    first = raw.index("<ol>")
    return lines, steps(raw[first:])


def read(items, shapes):
    """Match every address exactly once. Return only the named captures."""
    require(list(items), list(shapes), "algorithm step order or nesting")
    result = {}
    for path, shape in shapes.items():
        if isinstance(shape, str):
            require(items[path], shape, f"step {path}")
        else:
            match = shape.fullmatch(items[path])
            if not match or result.keys() & match.groupdict().keys():
                raise ValueError(f"unexpected step {path}: {items[path]}")
            result.update(match.groupdict())
    return result
