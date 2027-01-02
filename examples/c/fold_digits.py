"""Produce small, independently checked certificates for concrete unsigned operations."""

from dataclasses import dataclass
import operator

OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "^": operator.xor, "|": operator.or_}


def digits(n, size):
    return [n >> (4 * i) & 15 for i in range(size)]


def short(xs):
    while xs and not xs[-1]:
        xs.pop()
    return xs


def row(m, x, y, size):
    """One digit times a word plus another word, reduced to the requested width."""
    carry, result, cs = 0, [], []
    for a, b in zip(digits(x, size), digits(y, size)):
        carry, d = divmod(m * a + b + carry, 16)
        result.append(d)
        cs.append(carry)
    return result, short(cs)


def rows(x, y, size):
    """Each step fixes one output digit. Its upper digits become the next addend."""
    add = 0
    result = []
    for i in range(size):
        seq, carries = row(x & 15, y, add, size - i)
        result.append(f"Digits::Row::mk({seq[1:]}, {carries})")
        add = ((x & 15) * y + add) >> 4
        x >>= 4
    return "[" + ", ".join(result) + "]"


@dataclass(frozen=True)
class Value:
    n: int
    proof: str


class Calculation:
    """Keep a proof for every edge, including any truncated carries."""

    def __init__(self, w, r):
        self.w = w
        self.r = r
        self.size = r // 4
        self.bindings = []
        self.cache = {}

    def name(self, n, expr):
        if expr not in self.cache:
            var = f"v{len(self.bindings)}"
            self.bindings.append(f"                let {var} := {expr};")
            self.cache[expr] = Value(n, var)
        return self.cache[expr]

    def constant(self, n):
        ds = digits(n, self.size)
        if n < 256:
            return self.name(n, f"Digits::small({self.r}, {n}, {ds}, Refl())")
        return self.name(n, f"Digits::literal({self.r}, {ds})")

    def element(self, n):
        if self.w == self.r:
            return self.constant(n)
        return self.name(n, f"Digits::extend({self.w}, {self.r}, {n}, {digits(n, self.size)}, by omega, Refl())")

    def result(self, op, a, b):
        z = OPS[op](a.n, b.n) & ((1 << self.r) - 1)
        size = self.size
        args = f"{self.r}, {digits(a.n, size)}, {digits(b.n, size)}, {digits(z, size)}"
        fn = {"+": "add", "-": "sub", "*": "mul", "^": "bxor", "|": "bor"}[op]
        if op in ("+", "-"):
            _, carries = row(1, a.n if op == "+" else z, b.n, size)
            method = "plus" if op == "+" else "minus"
            check = f"Digits::{method}({args}, {carries}, Refl(), Refl())"
        elif op == "*":
            check = f"Digits::times({args}, {rows(a.n, b.n, size)}, Refl(), Refl())"
        else:
            bit = "xor" if op == "^" else "or"
            check = f"Digits::mapped(Bool::{bit}, {args}, Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl())"
        return self.name(z, f"cong_args(BitVec::{fn}, {a.proof}, {b.proof}).trans({check})")

    def update(self, term, acc, x):
        if isinstance(term, int):
            return self.constant(term)
        if term == "acc":
            return acc
        if term == "x":
            return x
        op, a, b = term
        return self.result(op, self.update(a, acc, x), self.update(b, acc, x))

    def fold(self, rule, xs):
        acc = self.constant(rule.seed)
        for x in xs:
            acc = self.update(rule.step, acc, self.element(x))
        return "{\n" + "\n".join(self.bindings) + f"\n                {acc.proof}\n            }}"
