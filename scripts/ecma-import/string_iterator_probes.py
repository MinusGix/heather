"""Certify retained String iterator results using the complete run from construction."""
from dataclasses import dataclass

from probe_results import Probe, bit
import unicode_probes as utf


def unit(n):
    return "UnicodeTrace::" + utf.unit(n)


def units(xs):
    return "[" + ", ".join(map(unit, xs)) + "]"


@dataclass(frozen=True)
class Case:
    text: tuple[int, ...]

    def calls(self):
        return sum(1 for _ in utf.steps(self.text)) + 1

    def input(self):
        return [self.text, self.calls()]

    def term(self):
        return f"c.watch(c.open_text(sym, fmt, proto, JSString::units({units(self.text)})), {self.calls()}, s)"


def cases():
    for case in utf.cases():
        yield Case(case.units)


def sample(row):
    if row == ["Wrong"]:
        return "UnexpectedResult"
    if not isinstance(row, list) or len(row) != 3 or row[0] != "Result":
        raise ValueError("expected String iterator result")
    _, value, done = row
    if value == "Undefined":
        v = "Undefined"
    else:
        if type(value) is not list or any(type(n) is not int or not 0 <= n < 65536 for n in value):
            raise ValueError("expected UTF-16 code units")
        v = f"Str(JSString::units({units(value)}))"
    return f"SeenValue({v}, {bit(done)})"


def decode(rows):
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected at least one String iterator result")
    return "[" + ", ".join(map(sample, rows)) + "]"


def predict(case):
    values = [[x] if y is None else [x, y] for _, x, y, _ in utf.steps(case.text)]
    return decode([["Result", v, False] for v in values] + [["Result", "Undefined", True]])


def certificate(case):
    yield "    {"
    yield "        certified_trace(c, s, sym, fmt, proto, ok,"
    indent = "            "
    depth = 1
    for tag, x, y, _ in utf.steps(case.text):
        if tag == "pair":
            line = f"unit_pair({unit(x)}, {unit(y)}, by omega, by omega, by omega, by omega,"
        elif tag in ("high", "low"):
            op = "lead_only" if tag == "high" else "trail_only"
            line = f"{op}({unit(x)}, by omega, by omega,"
        else:
            bound = ("Inl(le_of_leb(Refl()))" if x < 0x8000 else
                     "Inl(by omega)" if tag == "before" else "Inr(by omega)")
            line = f"plain_unit({unit(x)}, {bound},"
        yield indent + line
        depth += 1
        indent += "    "
    yield indent + "no_units" + ")" * depth
    yield "    }"


PROBE = Probe("string_iterators_checked", "stringiter", "string_certificates", "Generator",
              "<X>(c: Client<ℕ, X>, s: Heap<ℕ, X>, sym: ℕ, fmt: DecimalFormat, proto: ℕ, ok: Ready(s))",
              certificate=certificate, observation_args="(c, s, sym, fmt, proto, ok)")
