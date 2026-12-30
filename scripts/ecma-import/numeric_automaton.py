"""Compile separator-free numeric grammars to a deterministic Heather scanner.

Alternatives and optionals introduce epsilon edges. The only recursion
in this fragment is positive repetition, on either side. A prefix must
emit a unique action even before the rest of the string is available.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import count
import re

SPACE = -1  # a disjoint class supplied by the whitespace tables


@dataclass(frozen=True)
class Move:
    kind: str
    value: int | None = None


SKIP = Move("Skip")


class Graph:
    def __init__(self, productions, values, bases):
        self.rules = productions
        self.values = values
        self.bases = bases
        self.nodes = count()
        self.edges = defaultdict(lambda: defaultdict(set))

    def edge(self, i, j, symbol=None, action=SKIP):
        self.edges[i][symbol].add((action, j))

    def terminal(self, i, j, name, word, place):
        if name in self.values:
            if word not in self.values[name]:
                raise ValueError(f"no MV of {word!r} in {name}")
            self.edge(i, j, ord(word), Move(place, self.values[name][word]))
        elif name == "ExponentIndicator" and len(word) == 1:
            self.edge(i, j, ord(word))
        elif name in ("StrDecimalLiteral", "SignedInteger") and word in ("+", "-"):
            minus = "ExponentMinus" if place == "ExponentDigit" else "Minus"
            self.edge(i, j, ord(word), SKIP if word == "+" else Move(minus))
        elif name == "StrUnsignedDecimalLiteral" and word == ".":
            self.edge(i, j, ord(word))
        elif name == "StrUnsignedDecimalLiteral" and word == "Infinity":
            for char in word[:-1]:
                k = next(self.nodes)
                self.edge(i, k, ord(char))
                i = k
            self.edge(i, j, ord(word[-1]), Move("Infinite"))
        elif (m := re.fullmatch(r"(Binary|Octal|Hex)IntegerLiteral", name)) and re.fullmatch("0.", word):
            # Prefix 0 is still compatible with decimal syntax. Its digit
            # is discarded by the radix switch only when it actually fires.
            k = next(self.nodes)
            self.edge(i, k, ord("0"), Move("WholeDigit", 0))
            self.edge(k, j, ord(word[1]), Move("Radix", self.bases[m[1] + "Digit"]))
        else:
            raise ValueError(f"uninterpreted terminal {name} {word!r}")

    def expand(self, i, j, name, place="WholeDigit", stack=()):
        if name in stack:
            raise ValueError(f"unsupported recursion through {name}")
        if name == "StrWhiteSpaceChar":
            self.edge(i, j, SPACE)
            return
        alts = self.rules[name]
        stack = (*stack, name)
        if name == "StrWhiteSpace" and alts == ["StrWhiteSpaceChar StrWhiteSpace?"]:
            self.repeat(i, j, "StrWhiteSpaceChar", place, stack)
        elif name.endswith("Digits") and alts == [name[:-1], f"{name}[?Sep] {name[:-1]}"]:
            self.repeat(i, j, name[:-1], place, stack)
        else:
            for body in alts:
                self.sequence(i, j, name, body.split(), place, stack)

    def repeat(self, i, j, item, place, stack):
        # Never loop back to the shared source of other alternatives.
        first, last = next(self.nodes), next(self.nodes)
        self.edge(i, first)
        self.expand(first, last, item, place, stack)
        self.edge(last, first)
        self.edge(last, j)

    def sequence(self, i, j, name, symbols, place, stack):
        if not symbols:
            raise ValueError(f"unexpected empty production in {name}")
        for n, symbol in enumerate(symbols):
            k = j if n == len(symbols) - 1 else next(self.nodes)
            if word := re.fullmatch(r"`([^`]+)`", symbol):
                self.terminal(i, k, name, word[1], place)
                if word[1] == ".":
                    place = "FractionDigit"
            else:
                if symbol.endswith("?"):
                    self.edge(i, k)
                child = symbol.rstrip("?").split("[")[0]
                self.expand(i, k, child, "ExponentDigit" if name == "ExponentPart" else place, stack)
            i = k

    def closure(self, items):
        seen = set(items)
        todo = list(seen)
        while todo:
            for _, dest in self.edges[todo.pop()].get(None, ()):
                if dest not in seen:
                    todo.append(dest)
                    seen.add(dest)
        return frozenset(seen)

    def compile(self):
        first, integer, number = next(self.nodes), next(self.nodes), next(self.nodes)
        self.expand(first, integer, "StringIntegerLiteral")
        self.expand(first, number, "StringNumericLiteral")
        states = [self.closure([first])]
        numbers = {states[0]: 0}
        rows = []
        for state in states:
            if integer in state and number not in state:
                raise ValueError("integer spelling missing from Number grammar")
            accept = "EitherGoal" if integer in state else "NumberGoal" if number in state else "Incomplete"
            targets = defaultdict(set)
            for node in state:
                for c, choices in self.edges[node].items():
                    if c is not None:
                        targets[c].update(choices)
            row = {}
            for c, choices in sorted(targets.items()):
                actions = {move for move, _ in choices}
                if len(actions) != 1:
                    raise ValueError(f"ambiguous value for transition on {c}")
                dest = self.closure(j for _, j in choices)
                if dest not in numbers:
                    numbers[dest] = len(states)
                    states.append(dest)
                row[c] = numbers[dest], actions.pop()
            rows.append((accept, row))
        return rows

def check_quotient(rows, smaller):
    """Every word induces the same actions and ends with the same two answers."""
    todo = [(0, 0)]
    seen = set()
    while todo:
        i, j = todo.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        left, a = rows[i]
        right, b = smaller[j]
        if left != right or a.keys() != b.keys():
            raise ValueError(f"different accepting goals or transitions at {i}, {j}")
        for c, (dest, move) in a.items():
            other, step = b[c]
            if step != move:
                raise ValueError(f"different digit actions at {i}, {j} on {c}")
            todo.append((dest, other))


def minimize(rows):
    """Moore refinement with output actions as well as acceptance and successors."""
    groups = [0] * len(rows)

    def remap(row):
        return {c: (groups[j], move) for c, (j, move) in row.items()}

    while True:
        index = {}
        refined = []
        for accept, row in rows:
            key = accept, tuple(remap(row).items())
            refined.append(index.setdefault(key, len(index)))
        if refined == groups:
            break
        groups = refined
    smaller = [(accept, dict(edges)) for accept, edges in index]
    check_quotient(rows, smaller)
    return smaller


def ranges(codes):
    start = last = codes[0]
    for c in codes[1:]:
        if c != last + 1:
            yield start, last
            start = c
        last = c
    yield start, last


def condition(a, b):
    if a == SPACE:
        return "white(c)"
    return f"c == {a}" if a == b else f"{a} <= c && c <= {b}"


def show_row(row, base):
    # A run of consecutive digit values can be decoded by subtracting a
    # constant. Never put a gap or a change of radix inside the interval.
    groups = defaultdict(list)
    for c, (dest, move) in row.items():
        offset = arg = move.value
        if move.kind.endswith("Digit"):
            if c < move.value:
                raise ValueError("digit exceeds its code point")
            offset, arg = c - move.value, None
        groups[dest, move.kind, offset, arg].append(c)
    for (dest, kind, offset, arg), codes in sorted(groups.items(), key=lambda pair: pair[1][0] == SPACE):
        test = " || ".join(condition(a, b) for a, b in ranges(codes))
        action = kind
        if kind.endswith("Digit"):
            action += f"({codes[0] - offset})" if len(codes) == 1 else f"(c - {offset})"
        elif arg is not None:
            action += f"({arg})"
        proof = "Refl()"
        if kind.endswith("Digit") and len(codes) > 1:
            if len(list(ranges(codes))) != 1:
                raise ValueError("gap in a digit class")
            limit = 10 if kind == "ExponentDigit" else base
            test = "digit: " + test
            proof = f"interval_digit(c, {codes[0]}, {codes[-1]}, {offset}, {limit}, digit, Refl(), Refl())"
        written = "Triv"
        if kind.endswith("Digit"):
            if len(codes) == 1:
                test = "seen: " + test
                written = f"one_digit(c, {codes[0]}, {codes[0] - offset}, seen, by decide)"
            else:
                written = f"marked_digit(c, {codes[0]}, {codes[-1]}, {offset}, digit, by decide)"
            if kind != "ExponentDigit":
                written = f"⟨Triv, {written}⟩"
        elif kind in ("Minus", "ExponentMinus"):
            test = "seen: " + test
            written = "⟨Refl(), Triv, seen⟩" if kind == "Minus" else "seen"
        yield (f"                if {test} {{\n"
               f"                    return Some(Arc::mk(Q{dest}, {action}, Refl(), Refl(), {proof}, {written}));\n"
               "                }")


def can_reach_integer(rows):
    live = {i for i, (accept, _) in enumerate(rows) if accept == "EitherGoal"}
    while True:
        previous = live.copy()
        live.update(i for i, (_, row) in enumerate(rows) if any(j in previous for j, _ in row.values()))
        if previous == live:
            return live


def labels(rows):
    """Facts about arriving prefixes, joining the two signs and all four bases."""
    incoming = [set() for _ in rows]
    pending = [(0, 10, False)]
    while pending:
        i, base, negative = pending.pop()
        if (base, negative) in incoming[i]:
            continue
        incoming[i].add((base, negative))
        for j, move in rows[i][1].values():
            following = move.value if move.kind == "Radix" else base
            pending.append((j, following, negative or move.kind == "Minus"))
    for cases in incoming:
        bases = {b for b, _ in cases}
        if not bases:
            raise ValueError("unreachable numeric phase")
        # A shared trailing-whitespace state has no single base. In
        # that state the strict digit bound below prohibits any digit.
        yield (bases.pop() if len(bases) == 1 else 0), any(negative for _, negative in cases)


def guards(rows):
    facts = list(labels(rows))
    lines = ["    // Zero marks a join with no single radix.", "    fn base(q: Phase) → ℕ {", "        match q {"]
    for i, (n, _) in enumerate(facts):
        lines.append(f"            Q{i} => {n},")
    lines += ["        }", "    }", "", "    fn signed(q: Phase) → Bool {", "        match q {"]
    for i, (_, signed) in enumerate(facts):
        lines.append(f"            Q{i} => {str(signed).lower()},")
    lines.extend("""        }
    }

    fn follows(q, next: Phase, a: Action) → Bool {
        let b := base(q);
        let same := base(next) == 0 || base(next) == b;
        match a {
            Radix(n) => (n == 2 || n == 8 || n == 16) && ! signed(q) && base(next) == n,
            Minus => b == 10 && signed(next) && same,
            _ => same && (! signed(q) || signed(next)),
        }
    }

    fn digit_fits(q: Phase, a: Action) → Bool {
        match a {
            WholeDigit(d) => d < base(q),
            FractionDigit(d) => d < base(q),
            ExponentDigit(d) => d < 10,
            _ => true,
        }
    }

    theorem interval_digit(
        c, lo, hi, offset, radix: ℕ,
        test: lo <= c ∧ c <= hi,
        within: Nat::le_bool(Succ(hi), offset + radix) = true,
        positive: Nat::le_bool(1, radix) = true,
    ): Nat::le_bool(Succ(c - offset), radix) = true {
        have bound := test.right;
        have limit := le_of_leb(within);
        have nonzero := le_of_leb(positive);
        leb_true(by omega)
    }

    // A bound alone cannot distinguish two digits of the same radix.
    // Check the payload against the code unit consumed on this edge.
    fn DigitAt(c, d: ℕ) → Sort {
        (d < 10 ∧ c = 48 + d) ∨ (10 <= d ∧ d < 16 ∧ (c = 55 + d ∨ c = 87 + d))
    }

    fn Alphabet(lo, hi, offset: ℕ) → Sort {
        (offset = 48 ∧ 48 <= lo ∧ hi <= 57)
            ∨ ((offset = 55 ∨ offset = 87) ∧ offset + 10 <= lo ∧ hi <= offset + 15)
    }

    theorem marked_digit(
        c, lo, hi, offset: ℕ,
        test: lo <= c ∧ c <= hi,
        region: Alphabet(lo, hi, offset),
    ): DigitAt(c, c - offset) {
        have a := test.left;
        have b := test.right;
        match region {
            Inl(dec) => {
                have low := dec.right.left;
                have high := dec.right.right;
                rw(dec.left);
                Inl(⟨by omega, by omega⟩)
            },
            Inr(hex) => {
                have low := hex.right.left;
                have high := hex.right.right;
                have code: c = offset + (c - offset) := by omega;
                have letter: c = 55 + (c - offset) ∨ c = 87 + (c - offset) := match hex.left {
                    Inl(eq) => Inl({ rw(-eq); code }),
                    Inr(eq) => Inr({ rw(-eq); code }),
                };
                Inr(⟨by omega, by omega, letter⟩)
            },
        }
    }

    theorem one_digit(c, k, d: ℕ, seen: c = k, alphabet: DigitAt(k, d)): DigitAt(c, d) { rw(seen); alphabet }

    fn Started(q: Phase) → Sort {
        match q {
            Q0 => Empty,
            _ => Unit,
        }
    }

    fn Written(q, next: Phase, c: ℕ, a: Action) → Sort {
        match a {
            Minus => q = Q0 ∧ Started(next) ∧ c = 45,
            WholeDigit(d) => Started(next) ∧ DigitAt(c, d),
            FractionDigit(d) => Started(next) ∧ DigitAt(c, d),
            ExponentDigit(d) => DigitAt(c, d),
            ExponentMinus => c = 45,
            _ => Unit,
        }
    }
""".splitlines())
    return lines


def emit(rows, white):
    live = can_reach_integer(rows)
    prefixes = {0: ""}
    for i, (_, row) in enumerate(rows):
        for c, (dest, _) in row.items():
            prefixes.setdefault(dest, prefixes[i] + (" " if c == SPACE else chr(c)))
    lines = ["namespace NumericText {", "    inductive Phase {"]
    for i in range(len(rows)):
        lines.append(f'        Q{i}, // e.g. "{prefixes[i]}"')
    lines += ["    }", "", "    inductive Final {", "        Incomplete,", "        EitherGoal,",
              "        NumberGoal,", "    }", "", "    inductive Action {"]
    actions = {m.kind: m.value is not None for _, row in rows for _, m in row.values()}
    for kind, parameter in sorted(actions.items()):
        lines.append(f"        {kind}" + ("(n: ℕ)" if parameter else "") + ",")
    lines += ["    }", "", "    // Can an extension of this prefix still be an integer literal?",
              "    fn live(q: Phase) → Bool {", "        match q {"]
    for i in range(len(rows)):
        lines.append(f"            Q{i} => {str(i in live).lower()},")
    lines += ["        }", "    }", "", "    fn integral(a: Action) → Bool {", "        match a {",
              "            WholeDigit(_) => true,", "            Radix(_) => true,", "            Minus => true,",
              "            Skip => true,", "            _ => false,", "        }", "    }", "",
              *guards(rows), "", "    struct Arc(q: Phase, c: ℕ) {", "        next: Phase,", "        action: Action,",
              "        preserves: (! live(next) || live(q) && integral(action)) = true,",
              "        compatible: follows(q, next, action) = true,", "        fits: digit_fits(q, action) = true,",
              "        written: Written(q, next, c, action),", "    }",
              "", "    fn white(c: ℕ) → Bool {"]
    for a, b in ranges(white):
        lines.append(f"        if {condition(a, b)} {{\n            return true;\n        }}")
    lines += ["        false", "    }", "", "    fn finish(q: Phase) → Final {", "        match q {"]
    for i, (accept, _) in enumerate(rows):
        lines.append(f"            Q{i} => {accept},")
    lines += ["        }", "    }", "",
              "    // Every terminal is a BMP scalar. Neither an unpaired surrogate",
              "    // nor a pair denoting a supplementary code point can match.",
              "    fn step(q: Phase, c: ℕ) → Option<Arc(q, c)> {",
              "        if 55296 <= c && c <= 57343 {", "            return None;", "        }",
              "        match q {"]
    for i, ((_, row), (base, _)) in enumerate(zip(rows, labels(rows), strict=True)):
        lines.append(f"            Q{i} => {{")
        lines.extend(show_row(row, base))
        lines += ["                None", "            },"]
    return "\n".join(lines + ["        }", "    }", "}", ""])
