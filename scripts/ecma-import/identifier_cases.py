"""Isolate each identifier use inside a short, unambiguous JS source."""
from dataclasses import dataclass
from itertools import product
import json

import reserved_schema
import unicode_id
from probe_results import bit
from source import pinned_snapshot


RULES = reserved_schema.source(pinned_snapshot())[2]
ROLES = ("Binding", "Reference", "Label")
FLAGS = tuple(product((False, True), repeat=2))
CONTROLS = ("a", "as", "async", "from", "get", "meta", "of", "set", "target", "using", "Yield", "Await", "IF")
KEYWORDS = tuple(dict.fromkeys((*RULES.reserved, *RULES.strict, *RULES.binding, *CONTROLS)))
# The extra combinations exercise grammar flags and their interaction
# with strictness. Each has literal and escaped spellings.
CONTEXTUAL = ("yield", "await", "let", "eval", "arguments", "async", "a")


def escape(word):
    i = len(word) // 2
    return word[:i] + r"\u{" + f"{ord(word[i]):x}" + "}" + word[i + 1:]


def utf16(word):
    data = word.encode("utf-16-le")
    return tuple(lo + 256 * hi for lo, hi in zip(data[::2], data[1::2], strict=True))


def quote(text):
    return json.dumps(text, ensure_ascii=False)


@dataclass(frozen=True)
class Spelling:
    raw: str
    decoded: str | None
    # A syntactically complete sequence can still fail a character test.
    rejected: tuple[int, ...] = ()

    def label(self):
        return "text_" + self.raw.encode("utf-8").hex()

    def term(self):
        return f"IdentifierText::input({quote(self.raw)})"


@dataclass(frozen=True)
class Use:
    role: str
    strict: bool
    generator: bool
    asynchronous: bool
    nested: bool
    module: bool = False

    def __post_init__(self):
        if self.role not in ROLES:
            raise ValueError("unknown identifier role")
        if self.module and (not self.strict or not self.nested and (self.generator or not self.asynchronous)):
            raise ValueError("wrong grammar parameters for module code")

    def body(self, spelling):
        # A shorthand property must be an IdentifierReference. An
        # expression alone could instead be a literal or a keyword.
        return {"Binding": f"var {spelling};", "Reference": "({ " + spelling + " });",
                "Label": spelling + ": ;"}[self.role]

    def source(self, spelling):
        return self.enclose(self.body(spelling))

    def enclose(self, statement):
        prefix = ("async " if self.asynchronous else "") + ("function*" if self.generator else "function")
        if self.module:
            # Test top-level grammar flags in an unreachable block.
            # Never evaluate a reference, and never call the function.
            head = prefix + " f()" if self.nested else "if (false)"
            return "module", head + " { " + statement + " }"
        strict = '"use strict"; ' if self.strict else ""
        body = strict + statement
        if self.nested:
            return "nested", prefix + " f() { " + body + " }"
        return prefix, body

    def context(self):
        if self.module:
            return f"IdentifierUse::in_module({bit(self.generator)}, {bit(self.asynchronous)})"
        body = r'[Strict::literal("\"use strict\"")]' if self.strict else "[]"
        enclosing = f"FunctionCode({body}, DynamicCode(Some([])))" if self.nested else f"DynamicCode(Some({body}))"
        return f"IdentifierUse::script({enclosing}, {bit(self.generator)}, {bit(self.asynchronous)})"

    def term(self):
        return f"Name({self.context()}, {self.role})"

    def permitted(self, word):
        if word in RULES.reserved and word not in RULES.exceptions:
            return False
        if self.generator and word == "yield" or self.asynchronous and word == "await":
            return False
        if self.module and word == RULES.module:
            return False
        return not (self.strict and (word in RULES.strict or self.role == "Binding" and word in RULES.binding))


@dataclass(frozen=True)
class Case:
    spelling: Spelling
    use: Use | None = None

    def input(self):
        if self.use:
            return self.use.source(self.spelling.raw)
        return "key", self.spelling.raw

    def __str__(self):
        return json.dumps(self.input(), ensure_ascii=True)

    def term(self):
        site = self.use.term() if self.use else "Property"
        return f"observe({site}, {self.spelling.term()})"

    def proposed(self):
        word = self.spelling.decoded
        if word is None:
            return ("syntax",)
        if self.use:
            return ("compiled",) if self.use.permitted(word) else ("syntax",)
        return "key", utf16(word)


def words():
    for word in KEYWORDS:
        for raw in (word, escape(word)):
            spelling = Spelling(raw, word)
            yield Case(spelling)
            pairs = FLAGS if word in CONTEXTUAL else ((False, False),)
            for role, strict, (gen, async_), nested in product(ROLES, (False, True), pairs, (False, True)):
                yield Case(spelling, Use(role, strict, gen, async_, nested))


def modules():
    for case in words():
        if case.use:
            continue
        s = case.spelling
        for role in ROLES:
            yield Case(s, Use(role, True, False, True, False, module=True))
            pairs = FLAGS if s.decoded in CONTEXTUAL else ((False, False),)
            for gen, async_ in pairs:
                yield Case(s, Use(role, True, gen, async_, True, module=True))


def properties():
    # Only this fixed vocabulary can reach the dot-access probe. Do not
    # interpret caller-supplied text as a JavaScript expression.
    for raw in (r"\u0061", r"\u{00000061}", r"\u{0000000000000061}"):
        yield Spelling(raw, "a")
    for raw in ("", "\\", r"\u", r"\u123", r"\u{}", r"\u{1", r"\u{6_1}", r"\u{110000}",
                r"\u{00110000}", r"\U0061", r"\x61", r"a\u00xz"):
        yield Spelling(raw, None)
    for name in ("$", "_", "__proto__", "constructor", "a0", "a$_"):
        yield Spelling(name, name)
        yield Spelling(escape(name), name)
    yield Spelling(r"\uD801\uDC00", None, (0xd801, 0xdc00))

    # Ask the pinned Unicode reader for a proposal. Heather checks
    # the lookup for the decoded code points, including the gaps.
    spans = unicode_id.runs(unicode_id.pinned())
    for prefix, n in (
        ("", 0x30), ("", 0xb7), ("a", 0xb7), ("", 0xe9), ("e", 0x301), ("", 0x301),
        ("", 0x88f), ("", 0x1c89), ("", 0x200c), ("", 0x200d), ("a", 0x200c), ("a", 0x200d),
        ("", 0x2118), ("", 0x212a), ("", 0x309b), ("", 0xa7cb), ("", 0xd800), ("", 0xdc00),
        ("", 0x10400), ("", 0x10940), ("", 0x1f600),
    ):
        *_, start, part = unicode_id.locate(spans, n)
        forms = [prefix + r"\u{" + f"{n:x}" + "}"]
        if n < 0x10000:
            forms.append(prefix + fr"\u{n:04X}")
        if not 0xd800 <= n < 0xe000:
            forms.append(prefix + chr(n))
        for raw in forms:
            if (part if prefix else start):
                yield Spelling(raw, prefix + chr(n))
            else:
                yield Spelling(raw, None, (n,))


def cases(module=False):
    rows = list(modules()) if module else [*words(), *(Case(s) for s in properties())]
    if len({c.input() for c in rows}) != len(rows):
        raise ValueError("duplicate identifier probe")
    return rows
