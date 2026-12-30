"""Read the counted accumulator, digit dispatch and final sign extension.

The released loop calls three digit operations. The draft inlines the
operations, switches two arms and factors out the common addition. Keep
both dispatches separate until the proofs compare them.
"""
import hashlib
import re

from source import BITWISE_HEADERS, BITWISE_LOOP, DIGIT_HEADERS, DIRECTORY, PARAMETER, parse, read_algorithms
from structured import require


VAR = PARAMETER.pattern
TOKENS = {"`&amp;`": "BAnd", "`|`": "BOr", "`^`": "BXor"}
TOKEN = "(?:" + "|".join(map(re.escape, TOKENS)) + ")"
NAMES = {f"Binary{k}": f"binary_{k.lower()}" for k in ("And", "Or", "Xor")}
METHODS = {f"BigInt::bitwise{k}": f"bitwise_{k.lower()}" for k in ("AND", "OR", "XOR")}
UNTIL = re.compile(rf"Repeat, until \(({VAR}) = 0 or \1 = -1\) and \(({VAR}) = 0 or \2 = -1\),")
ADVANCE = re.compile(rf"Set ({VAR}) to \(\1 - ({VAR})\) / 2\.")
DIGIT = re.compile(rf"({VAR}) modulo 2")
HELPER = re.compile(rf"(Binary(?:And|Or|Xor))\(({VAR}(?: modulo 2)?), ({VAR}(?: modulo 2)?)\)")
PRIMITIVES = {
    "<code>AND</code>": "x && y",
    "<code>OR</code> (inclusive OR)": "x || y",
    "<code>XOR</code> (exclusive OR)": "x.xor(y)",
}


def math_step(line):
    text = line.lstrip().removeprefix("1. ")
    return UNTIL.fullmatch(text) or ADVANCE.fullmatch(text)


def lookup(names, ref):
    require(ref in names, f"unbound bitwise operand {ref}")
    return names[ref]


def binary(rule, names):
    steps = list(parse(rule))
    default = steps.pop()
    require(not default.branch and default.text in ("Return 0", "Return 1"), "expected a default bit")
    last = "true" if default.text.endswith("1") else "false"
    for step in reversed(steps):
        cond = re.fullmatch(rf"({VAR}) = ([01]) (and|or) ({VAR}) = ([01])", step.text)
        result, = step.branch
        require(cond and not result.branch and result.text in ("Return 0", "Return 1"), "expected a binary digit test")
        left = ("" if cond[2] == "1" else "! ") + lookup(names, cond[1])
        right = ("" if cond[5] == "1" else "! ") + lookup(names, cond[4])
        op = "&&" if cond[3] == "and" else "||"
        value = "true" if result.text.endswith("1") else "false"
        last = f"if {left} {op} {right} {{ {value} }} else {{ {last} }}"
    return f"fn JSBigInt::{NAMES[rule.name]}(x, y: Bool) → Bool {{ {last} }}"


class Loop:
    def __init__(self, rule, draft):
        self.op, self.x, self.y = (x for x, _ in rule.parameters)
        self.bound = {self.op, self.x, self.y}
        self.steps = rule.steps
        self.at = 0
        self.draft = draft

    def take(self, depth):
        prefix = "  " * depth + "1. "
        require(self.at < len(self.steps) and self.steps[self.at].startswith(prefix),
                f"expected bitwise step {self.at + 1} at depth {depth}")
        self.at += 1
        return self.steps[self.at - 1][len(prefix):]

    def expect(self, depth, expected):
        require(self.take(depth) == expected, f"expected {expected!r} at bitwise step {self.at}")

    def bind(self, depth, expression):
        result = re.fullmatch(rf"Let ({VAR}) be " + re.escape(expression) + r"\.", self.take(depth))
        require(result and result[1] not in self.bound, f"expected a fresh binding of {expression}")
        self.bound.add(result[1])
        return result[1]

    def application(self, expr, sign):
        if self.draft:
            args = f"({self.x} modulo 2) and ({self.y} modulo 2)" if sign else f"{self.dx} and {self.dy}"
            for op, value in PRIMITIVES.items():
                if expr == f"the result of applying the single-bit {op} operation to {args}":
                    return value
            raise ValueError("expected a single-bit operation on both operands")
        call = HELPER.fullmatch(expr)
        require(call, "expected a binary digit call")
        args = {f"{self.x} modulo 2": "x", f"{self.y} modulo 2": "y"} if sign else {self.dx: "x", self.dy: "y"}
        return f"JSBigInt::{NAMES[call[1]]}({lookup(args, call[2])}, {lookup(args, call[3])})"

    def choose(self, depth, sign):
        cases = {}
        target = None
        for prefix in ("If", "Else if", "Assert:"):
            if prefix == "Assert:":
                self.expect(depth, "Else,")
                test = self.take(depth + 1)
                suffix = "."
            else:
                test = self.take(depth)
                suffix = ", then"
            m = re.fullmatch(rf"{prefix} {self.op} is ({TOKEN})" + re.escape(suffix), test)
            require(m and m[1] not in cases, f"expected a distinct operator at step {self.at}")
            statement = self.take(depth + 1)
            if sign or self.draft:
                let = re.fullmatch(rf"Let ({VAR}) be (.+)\.", statement)
                require(let and let[1] not in self.bound and target in (None, let[1]), "expected a common fresh bit")
                target, expr = let.groups()
            else:
                head = f"Set {self.total} to {self.total} + 2<sup>{self.index}</sup> × "
                require(statement.startswith(head) and statement.endswith("."), "expected an aligned digit addition")
                expr = statement[len(head):-1]
            cases[m[1]] = self.application(expr, sign)
        if target:
            self.bound.add(target)
        return cases, target

    def read(self):
        for arg in (self.x, self.y):
            self.expect(0, f"Set {arg} to ℝ({arg}).")
        self.total = self.bind(0, "0")
        self.index = self.bind(0, "0")
        test = UNTIL.fullmatch(self.take(0))
        require(test and test.groups() == (self.x, self.y), "expected both signs to stabilize")
        self.dx = self.bind(1, f"{self.x} modulo 2")
        self.dy = self.bind(1, f"{self.y} modulo 2")
        low, bit = self.choose(1, False)
        if self.draft:
            self.expect(1, f"Set {self.total} to {self.total} + 2<sup>{self.index}</sup> × {bit}.")
        self.expect(1, f"Set {self.index} to {self.index} + 1.")
        for arg, digit in ((self.x, self.dx), (self.y, self.dy)):
            update = ADVANCE.fullmatch(self.take(1))
            require(update and update.groups() == (arg, digit), "expected exact halving after removing the low bit")
        high, sign = self.choose(0, True)
        self.expect(0, f"If {sign} ≠ 0, then")
        self.expect(1, f"Set {self.total} to {self.total} - 2<sup>{self.index}</sup>.")
        self.expect(1, "NOTE: This extends the sign.")
        self.expect(0, f"Return the BigInt value for {self.total}.")
        require(self.at == len(self.steps), "unexpected trailing bitwise steps")
        return low, high


def dispatch(name, cases):
    arms = "\n".join(f"        {op} => {cases[token]}," for token, op in TOKENS.items())
    return f"""fn {name}(op: BitLoop::Op, x, y: Bool) → Bool {{
    match op {{
{arms}
    }}
}}"""


def loop(rule, *, draft=False):
    low, high = Loop(rule, draft).read()
    ns = "DraftBits" if draft else "JSBigInt"
    return f"""{dispatch(ns + '::result_bit', low)}

{dispatch(ns + '::sign_bit', high)}

fn {ns}::stop(x, y: ℤ) → Bool {{ (x == 0 || x == -1) && (y == 0 || y == -1) }}

fn {ns}::step(op: BitLoop::Op, s: BitLoop::State) → BitLoop::State {{
    let x: Bool := s.x % 2 == 1;
    let y: Bool := s.y % 2 == 1;
    let r := s.result + OfNat(2 ^ s.shift) * BitLoop::weight({ns}::result_bit(op, x, y));
    let i := s.shift + 1;
    BitLoop::State::mk((s.x - BitLoop::weight(x)) / 2, (s.y - BitLoop::weight(y)) / 2, r, i)
}}

fn {ns}::finish(op: BitLoop::Op, s: BitLoop::State) → ℤ {{
    let sign := {ns}::sign_bit(op, s.x % 2 == 1, s.y % 2 == 1);
    if sign {{ s.result - OfNat(2 ^ s.shift) }} else {{ s.result }}
}}

fn {ns}::machine → BitLoop::Machine {{
    BitLoop::Machine::mk({ns}::stop, {ns}::step, {ns}::finish)
}}

fn {ns}::bitwise(op: BitLoop::Op, x, y: ℤ) → ℤ {{ BitLoop::evaluate({ns}::machine, op, x, y) }}"""


def operation(rule):
    if rule.clause == BITWISE_LOOP:
        return loop(rule)
    names = {p: local.strip("_") for p, local in rule.parameters}
    if rule.clause in DIGIT_HEADERS:
        return binary(rule, names)
    step, = rule.steps
    call = re.fullmatch(rf"1\. Return BigIntBitwiseOp\(({TOKEN}), ({VAR}), ({VAR})\)\.", step)
    require(call, "expected an operation token and two BigInts")
    args = f"{TOKENS[call[1]]}, {lookup(names, call[2])}, {lookup(names, call[3])}"
    return f"fn JSBigInt::{METHODS[rule.name]}(x, y: ℤ) → ℤ {{ JSBigInt::bitwise({args}) }}"


def update(types, path, text, catalog):
    """Type-changing initializations and the integer loop invariant."""
    if m := re.fullmatch(rf"Set ({VAR}) to ℝ\(\1\)\.", text):
        require(types.get(m[1]) == "BigInt", "expected conversion of a BigInt")
        types[m[1]] = "MathInteger"
    elif m := re.fullmatch(rf"Let ({VAR}) be 0\.", text):
        require(path in ((3,), (4,)) and m[1] not in types, "expected accumulator and bit index")
        types[m[1]] = "MathInteger" if path == (3,) else "Index"
    elif m := ADVANCE.fullmatch(text):
        require(types.get(m[1]) == "MathInteger" and types.get(m[2]) == "BinaryDigit", "invalid digit removal")
    elif m := re.fullmatch(rf"Set ({VAR}) to \1 \+ 1\.", text):
        require(types.get(m[1]) == "Index", "expected a bit index")
    elif m := re.fullmatch(rf"Set ({VAR}) to \1 ([+-]) 2<sup>({VAR})</sup>(?: × (.+))?\.", text):
        require(types.get(m[1]) == "MathInteger" and types.get(m[3]) == "Index", "expected a scaled bit")
        call = m[4] and HELPER.fullmatch(m[4])
        if m[2] == "+":
            require(call and catalog[call[1]].result == "BinaryDigit", "expected a digit result")
        else:
            require(m[4] is None, "expected subtraction of the sign weight")
    else:
        return False
    return True


# The draft replaces BinaryAnd/Or/Xor with single-bit operations. Only
# retire those source obligations if the old ids are explicitly preserved.
DRAFT = {BITWISE_LOOP: BITWISE_HEADERS[BITWISE_LOOP]}
SNAPSHOT = DIRECTORY / "draft-bitwise.html"
OUTPUT = DIRECTORY / "draft_bitwise.hthr"
PIN = "33dbd984e9f90af3aaa3d6d22bffd8a1533e264e4b0cb01b7f108d06f4b5d1f5"


def inlined(text):
    marker = f'<emu-clause id="{BITWISE_LOOP}" type="abstract operation" oldids="{",".join(DIGIT_HEADERS)}">'
    if marker not in text:
        return False
    require(all(f'id="{name}"' not in text for name in DIGIT_HEADERS), "duplicate single-bit operation")
    return True


def generate(snapshot, revision):
    require(hashlib.sha256(snapshot.encode()).hexdigest() == PIN, "expected pinned draft BigIntBitwiseOp")
    require(inlined(snapshot), "expected inlined digit operations")
    rule, = read_algorithms(snapshot, headers=DRAFT, productions={})
    return f"""// Translated from tc39/ecma262@{revision}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/draft.py --write.
import self::bigint_bits_kernel;

// ECMA-262 draft #{BITWISE_LOOP}
{loop(rule, draft=True)}
"""
