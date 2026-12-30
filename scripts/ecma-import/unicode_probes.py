"""Small UTF-16 certificates. Heather checks the predictor against the generated scan."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


def numbers(values):
    return "[" + ", ".join(map(hex, values)) + "]"


def unit(n):
    # Comparing upwards from zero is cheaper for small code units.
    return f"bounded({hex(n)}, Refl())" if n < 0x8000 else f"literal({hex(n)})"


def observation(row):
    if type(row) is not list or len(row) != 3:
        raise ValueError("expected well, code points, repaired units")
    well, points, units = row
    for values, limit in [(points, 0x110000), (units, 0x10000)]:
        if type(values) is not list or any(type(n) is not int or not 0 <= n < limit for n in values):
            raise ValueError("invalid code point or code unit")
    return f"Reading::mk({bit(well)}, {numbers(points)}, {numbers(units)})"


@dataclass(frozen=True)
class Case:
    units: tuple[int, ...]
    web: bool = False

    def input(self):
        return {"units": self.units, "web": self.web}

    def term(self):
        data = ", ".join(map(unit, self.units))
        return ("web" if self.web else "observe") + f"([{data}])"


def cases(web=False):
    # Both sides of each comparison in the local rules, and every possible
    # three-unit lookahead pattern, including high-high-low and high-low-low.
    kinds = (0x61, 0xd800, 0xdc00, 0xfffd)
    edge = (0, 1, 0x7f, 0x80, 0x300, 0x7ff, 0x800, 0xd7ff, 0xd801, 0xdbff,
            0xdc01, 0xdfff, 0xe000, 0xfeff, 0xfffe, 0xffff)
    extra = (
        (0xdbff, 0xdfff), (0xd800, 0xdfff), (0xdbff, 0xdc00),
        (0xd801, 0xdc01), (0xd83d, 0xde80), (0xd83d, 0xdca9),
        (0xfeff, 0, 0xdbff, 0xdfff), (0xdbff, 0xe000, 0xdc00),
        (0xd800, 0xdc00, 0xdbff, 0xdfff), (0xdbff, 0xdbff, 0xdfff, 0xdfff),
        (0x61, 0x301, 0x327), (0x26, 0x3d, 0x2b, 0x25),
        (0xd83d, 0xdc69, 0x200d, 0xd83d, 0xde80),
    )
    for length in range(4):
        for units in product(kinds, repeat=length):
            yield Case(units, web)
    for x in edge:
        yield Case((x,), web)
    for units in extra:
        yield Case(units, web)


def steps(units):
    i = 0
    while i < len(units):
        x = units[i]
        i += 1
        if 0xd800 <= x < 0xdc00 and i < len(units) and 0xdc00 <= units[i] < 0xe000:
            y = units[i]
            i += 1
            yield "pair", x, y, ((x - 0xd800) << 10) + y - 0xdc00 + 0x10000
        else:
            tag = "before" if x < 0xd800 else "high" if x < 0xdc00 else "low" if x < 0xe000 else "after"
            yield tag, x, None, x


def predict(case):
    well = True
    points, result = [], []
    for tag, x, y, cp in steps(case.units):
        points.append(cp)
        if tag == "pair":
            result += [x, y]
        elif tag in ("low", "high"):
            result.append(0xfffd)
            well = False
        else:
            result.append(x)
    return observation([well, points, result])


def blocks(inputs):
    leads = {x for case in inputs for tag, x, _, _ in steps(case.units) if tag == "pair"}
    for x in sorted(leads):
        d = x - 0xd800
        base = hex((d << 10) + 0x10000)
        yield f"    theorem block_{x:x}: Block(literal({hex(x)}), {base}) {{"
        yield f"        block(literal({hex(x)}), {hex(d)}, {base}, by omega, Refl(), by omega)"
        yield "    }"


def certificate(case):
    yield "    {"
    if case.web:
        yield "        rw(bridge);"
    indent = "        "
    depth = 0
    for tag, x, y, cp in steps(case.units):
        if tag == "pair":
            args = f"block_{x:x}, literal({hex(y)}), {hex(y - 0xdc00)}, {hex(cp)}, by omega, Refl(), by omega"
        elif x < 0x8000:
            args = f"{unit(x)}, le_of_leb(Refl())"
        else:
            args = f"{unit(x)}, by omega" + (", by omega" if tag in ("high", "low") else "")
        yield f"{indent}{tag}({args},"
        depth += 1
        indent += "    "
    yield indent + "end" + ")" * depth + ".right"
    yield "    }"


STRINGS = Probe("strings", "unicode", "unicode_observations", "UnicodeTrace", certificate=certificate, prelude=blocks)
WEB = Probe("web_strings_checked", "web-strings", "unicode_observations", "UnicodeTrace",
            certificate=certificate, prelude=blocks)
