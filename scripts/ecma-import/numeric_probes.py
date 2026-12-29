"""Witnesses for transitions in the two ECMA numeric string grammars."""
from collections import deque
from dataclasses import dataclass
import json
import re

from numeric_automaton import SPACE, minimize
from numeric_grammar import compile_grammar, pinned
from probe_results import Probe, bit, compare, prove

NUMERIC = Probe("numeric", "numeric", "numeric_observations", "NumericProbe")
RECORDS = Probe("numeric_records", "numeric", "numeric_observations", "NumericText")
DECIMAL = re.compile(r"([+-]?)([0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?)([0-9]+))?")
BASED = re.compile("0([bB][01]+|[oO][0-7]+|[xX][0-9a-fA-F]+)")


def character(label):
    return " " if label == SPACE else chr(label)


def witnesses(rows):
    """Reach each state by a shortest prefix. Complete each edge to an accepting path."""
    back = [[] for _ in rows]
    prefix = {0: ""}
    queue = deque(prefix)
    while queue:
        i = queue.popleft()
        for c, (j, _) in rows[i][1].items():
            back[j].append((i, character(c)))
            if j not in prefix:
                prefix[j] = prefix[i] + character(c)
                queue.append(j)
    suffix = {i: "" for i, (goal, _) in enumerate(rows) if goal != "Incomplete"}
    queue = deque(suffix)
    while queue:
        j = queue.popleft()
        for i, c in back[j]:
            if i not in suffix:
                suffix[i] = c + suffix[j]
                queue.append(i)
    if len(prefix) != len(rows) or len(suffix) != len(rows):
        raise ValueError("transition outside every accepting path")
    for i, (_, row) in enumerate(rows):
        yield prefix[i]
        yield prefix[i] + "_"
        for c, (j, _) in row.items():
            yield prefix[i] + character(c) + suffix[j]


def examples(rows, spaces):
    yield from witnesses(rows)
    for c in spaces:
        yield chr(c)
        yield chr(c) + "-2" + chr(c)
    for word in (
        "0000", "-0", "+09", "-0010", "123", "0xFa", "0B1101", "0o701", "-0o1", "+0x1", "-0b0",
        "0x1n", "1_2", "0b102", "0O8", "0xG", "00xF", "1 2", "1e2e3", ".e2", "-.5", "+.00e-0",
        "2.e2", "2.03E+04", "-12.34e-56", "1e309", "-0e-400", "+Infinity", "-Infinity", "infinity",
        "Infinity0", "NaN", "3\u0000", "\u00851", "\u180e0", "0\u200b", "1\u20282", "\uff11", "\u0660",
        "\ud8001", "2\udfff", "3\ud8004", "\ud835\udfd9", "\r\n+\t1", "\r\n\u00a0\ufeff",
    ):
        yield word


@dataclass(frozen=True)
class Case:
    text: str

    def __str__(self):
        return ascii(self.text)

    def input(self):
        units = list(map(ord, self.text))
        if any(c > 65535 for c in units):
            raise ValueError("supply UTF-16 code units, including both halves of a pair")
        return units

    def string(self):
        chars = ", ".join(f"CodeUnit::literal({c})" for c in self.input())
        return f"JSString::units([{chars}])"

    def term(self):
        return f"observe({self.string()})"


class Record(Case):
    def term(self):
        return f"pick({self.string()}, for_number)"


class Sweep:
    @staticmethod
    def input():
        return None


def check_sweep(engine, observed, spaces):
    expected = [[i, "0", "0"] for i in spaces] + [[i, chr(i), chr(i)] for i in range(48, 58)]
    if json.dumps(observed) != json.dumps(sorted(expected)):
        raise ValueError(f"{engine}: wrong one-unit results: {ascii(observed)[:1400]}")
    print(f"{engine}: both conversions agree on 65536 one-unit strings ({len(expected)} accepted).", flush=True)


def observation(pair):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("expected both conversions")
    n, b = pair
    number = r"-?(?:Infinity|(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:e[+-][0-9]+)?)"
    if n is not None and (not isinstance(n, str) or not re.fullmatch(number, n)):
        raise ValueError(f"expected a Number spelling or null: {n!r}")
    return result(n is not None, b)


def result(accepted, b):
    integer = "None"
    if b is not None:
        if not isinstance(b, str) or not re.fullmatch("0|-?[1-9][0-9]*", b):
            raise ValueError(f"expected canonical BigInt or null: {b!r}")
        integer = f"Some(Int::of_sign({bit(b.startswith('-'))}, {abs(int(b))}))"
    return f"Observation::mk({bit(accepted)}, {integer})"


def record(negative=False, base=10, digits="", fraction=0, down=False, exponent=0, infinite=False):
    ds = [int(d, base) for d in reversed(digits)]
    return (f"Some(Prefix::mk({bit(negative)}, {base}, {ds}, {fraction}, {bit(down)}, "
            f"{exponent}, {bit(infinite)}))")


def predict(text, spaces):
    """Independent of the automaton. No host Number or floating-point parser."""
    s = text.strip("".join(map(chr, spaces)))
    if not s:
        return record(), result(True, "0")
    if s in ("Infinity", "+Infinity", "-Infinity"):
        return record(s.startswith("-"), infinite=True), result(True, None)
    if BASED.fullmatch(s):
        base = {"x": 16, "b": 2, "o": 8}[s[1].lower()]
        value = str(int(s, base))
        return record(False, base, s[2:]), result(True, value)
    if m := DECIMAL.fullmatch(s):
        sign, coefficient, scale, exponent = m.groups()
        whole, point, fraction = coefficient.partition(".")
        prefix = record(sign == "-", 10, whole + fraction, len(fraction), scale == "-", int(exponent or "0"))
        return prefix, result(True, str(int(s)) if not point and exponent is None else None)
    return "None", result(False, None)


def corpus():
    states, white = compile_grammar(json.loads(pinned()))
    inputs = [Case(s) for s in dict.fromkeys(examples(minimize(states), white))]
    return white, inputs


def check(inputs, spaces, results, replay):
    predictions = {case: predict(case.text, spaces) for case in inputs}
    prove(RECORDS, [(Record(case.text), predictions[case][0]) for case in inputs], [], replay)
    answers = {}
    for engine, output in results.items():
        check_sweep(engine, output[0], spaces)
        answers[engine] = list(map(observation, output[1:]))
    return compare(NUMERIC, inputs, answers, replay, lambda case: predictions[case][1])
