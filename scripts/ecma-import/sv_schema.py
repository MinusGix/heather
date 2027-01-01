"""Read StringLiteral spelling, values, strictness and legacy octal weights."""
from dataclasses import dataclass
from html import unescape
import re

import digit_schema
import early_lists
import identifier_grammar
import syntax_grammar

SV = "sec-static-semantics-sv"
ERRORS = "sec-string-literals-early-errors"
TABLE = "table-string-single-character-escape-sequences"
PROSE = dict.fromkeys((SV, ERRORS))
QUOTES = {"Double": '"', "Single": "'"}
SIMPLE = "'\"\\bfnrtv"
LEGACY = "LegacyOctalEscapeSequence"
DECIMAL = "NonOctalDecimalEscapeSequence"
MV = {node: digit_schema.STRINGS for node in (LEGACY, "HexEscapeSequence", "Hex4Digits",
                                               "ZeroToThree", "FourToSeven")}
MV.update(dict.fromkeys(("OctalDigit", "CodePoint"), digit_schema.NUMERIC))


def symbols(chars):
    return (" ".join(f"`{c}`" for c in chars),)


def raw(quote):
    return f"SourceCharacter but not one of `{quote}` or `\\` or LineTerminator"


ZERO = "`0` [lookahead ∉ DecimalDigit]"
SHAPES = {
    "StringLiteral": tuple(f"`{q}` {k}StringCharacters? `{q}`" for k, q in QUOTES.items()),
    **{k + "StringCharacters": (f"{k}StringCharacter {k}StringCharacters?",) for k in QUOTES},
    **{k + "StringCharacter": (raw(q), "<LS>", "<PS>", "`\\` EscapeSequence", "LineContinuation")
       for k, q in QUOTES.items()},
    "LineContinuation": ("`\\` LineTerminatorSequence",),
    "LineTerminator": ("<LF>", "<CR>", "<LS>", "<PS>"),
    "LineTerminatorSequence": ("<LF>", "<CR> [lookahead != <LF>]", "<LS>", "<PS>", "<CR> <LF>"),
    "EscapeSequence": ("CharacterEscapeSequence", ZERO, LEGACY, DECIMAL, "HexEscapeSequence", "UnicodeEscapeSequence"),
    "CharacterEscapeSequence": ("SingleEscapeCharacter", "NonEscapeCharacter"),
    "SingleEscapeCharacter": symbols(SIMPLE),
    "NonEscapeCharacter": ("SourceCharacter but not one of EscapeCharacter or LineTerminator",),
    "EscapeCharacter": ("SingleEscapeCharacter", "DecimalDigit", "`x`", "`u`"),
    LEGACY: ("`0` [lookahead ∈ { `8`, `9` }]", "NonZeroOctalDigit [lookahead ∉ OctalDigit]",
             "ZeroToThree OctalDigit [lookahead ∉ OctalDigit]", "FourToSeven OctalDigit",
             "ZeroToThree OctalDigit OctalDigit"),
    "NonZeroOctalDigit": ("OctalDigit but not `0`",),
    "ZeroToThree": symbols("0123"),
    "FourToSeven": symbols("4567"),
    DECIMAL: symbols("89"),
    "HexEscapeSequence": digit_schema.SHAPES["HexEscapeSequence"],
    "Hex4Digits": ("HexDigit HexDigit HexDigit HexDigit",),
    "UnicodeEscapeSequence": identifier_grammar.SHAPES["UnicodeEscapeSequence"],
    "TemplateEscapeSequence": ("CharacterEscapeSequence", ZERO, "HexEscapeSequence", "UnicodeEscapeSequence"),
}
SETS = ("SingleEscapeCharacter", "ZeroToThree", "FourToSeven", DECIMAL)


def definition(node):
    return node + (" :: one of" if node in SETS else " ::")


def validate(grammar):
    def meta(rhs):
        rhs = rhs.replace("but not one of ", "but not ").replace(" or ", " ")
        rhs = rhs.replace("∈ { `8`, `9` }", "< {`8`, `9`}")
        return re.sub(r"(?:∉|!=) (\S+)\]", r"<! {\1}]", rhs)

    shapes = {k: tuple(map(meta, v)) for k, v in SHAPES.items()}
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), shapes, definition)


@dataclass(frozen=True)
class Rules:
    simple: tuple[int, ...]
    low: tuple[int, ...]
    high: tuple[int, ...]
    zero: int
    weights: tuple[tuple[int, ...], ...]
    constants: tuple[tuple[str, int], ...]
    backwards: tuple[str, ...]
    strict: bool


def weights(expr, first, size):
    """Require the operands in order, allowing the draft's commuted products."""
    names = [f"|{first}|", "|OctalDigit|"] if size == 2 else [
        f"|{first}|", "the first |OctalDigit|", "the second |OctalDigit|"]
    terms = re.split(r" (?:plus|\+) ", expr)
    if len(terms) != size or terms[-1] != "the MV of " + names[-1]:
        raise ValueError("wrong final octal digit")
    factors = []
    for i, (term, name) in enumerate(zip(terms[:-1], names[:-1], strict=True)):
        arg = re.escape("the MV of " + name)
        note = "64 (that is, 8<sup>2</sup>)"
        if size == 3 and i == 0:
            term = term.replace(note, "64")
        m = (re.fullmatch(rf"\(([1-9][0-9]*) times {arg}\)", term)
             or re.fullmatch(rf"\({arg} × ([1-9][0-9]*)\)", term))
        if not m:
            raise ValueError(f"wrong octal position for {name}")
        factors.append(int(m[1]))
    return (*factors, 1)


def legacy(text, origins):
    from source import clauses

    numeric, literal = digit_schema.NUMERIC, digit_schema.STRINGS
    sections = clauses(text, [numeric, literal])
    zero, places, digits = None, [], {}
    for line, entry in digit_schema.items(sections[numeric], text, 38):
        if LEGACY not in entry:
            continue
        if zero is not None or f"<emu-grammar>{LEGACY} :: `0`</emu-grammar>" not in entry:
            raise ValueError("unexpected legacy octal digit")
        m = re.search(r" is ([0-9])\.$", entry)
        if not m:
            raise ValueError("missing legacy zero value")
        zero = int(m[1])
        origins["zero"] = line
    if zero is None:
        raise ValueError("missing legacy zero rule")
    origins["weights"], origins["digits"] = [], {}
    for line, entry in digit_schema.items(sections[literal], text, 13):
        if "HexDigit" in entry or "Hex4Digits" in entry:
            continue  # Also checked by digit_schema.
        m = re.fullmatch(r"The MV of <emu-grammar>(\w+) :: (.+)</emu-grammar> is (.+)\.", entry)
        if not m:
            raise ValueError("malformed octal value rule")
        node, rhs, value = m.groups()
        if node == LEGACY:
            i = len(places) + 2
            if i >= len(SHAPES[node]) or rhs != SHAPES[node][i].split(" [lookahead")[0]:
                raise ValueError("wrong multi-digit octal production")
            places.append(weights(value, rhs.split()[0], len(rhs.split())))
            origins["weights"].append(line)
        else:
            if (node not in ("ZeroToThree", "FourToSeven") or rhs not in SHAPES[node][0].split()
                    or rhs in digits or not re.fullmatch("[0-9]", value)):
                raise ValueError("wrong octal head production")
            digits[rhs] = int(value)
            origins["digits"][rhs] = line
    if len(places) != 3 or len(digits) != 8:
        raise ValueError("missing octal values")
    low, high = (tuple(digits[key] for key in SHAPES[n][0].split()) for n in ("ZeroToThree", "FourToSeven"))
    return low, high, zero, tuple(places)


def escapes(text, origins):
    from source import table

    data = table(text, TABLE)
    heads = [" ".join(h.split()) for h in re.findall(r"<th>(.*?)</th>", data, re.S)]
    if heads != ["Escape Sequence", "Code Unit Value", "Unicode Character Name", "Symbol"]:
        raise ValueError("wrong escape table columns")
    names = {"`" + "\\\\" + ("\\" if c == "\\" else "") + c + "`": c for c in SIMPLE}
    # Ecmarkup doubles the backslash both in the prefix and in the
    # final cell of the escape for a literal backslash.
    start = text.index(data)
    found = {}
    origins["escapes"] = {}
    for match in re.finditer(r"<tr>(.*?)</tr>", data, re.S):
        if "<th>" in match[1]:
            continue
        cols = [c.strip() for c in re.findall(r"<td>(.*?)</td>", match[1], re.S)]
        if len(cols) != 4 or cols[0] not in names or not re.fullmatch(r"`0x[0-9A-Fa-f]{4}`", cols[1]):
            raise ValueError("malformed escape table row")
        key = names[cols[0]]
        if key in found:
            raise ValueError("duplicate single character escape")
        found[key] = int(cols[1][1:-1], 16)
        origins["escapes"][key] = [1 + text.count("\n", 0, start + pos) for pos in match.span()]
    if len(found) != len(SIMPLE) or data.count("<tr") != len(SIMPLE) + 1 or data.count("<td") != 4 * len(SIMPLE):
        raise ValueError("incomplete escape table")
    return tuple(found[c] for c in SIMPLE)


EMPTY = "the empty String"
UNIT = "the String value consisting of the code unit"
ENCODE = "the result of performing UTF16EncodeCodePoint on "
RAW = ENCODE + "the code point matched by |SourceCharacter|"
CONCAT = "the string-concatenation of the SV of |{}| and the SV of |{}|"
LABELS = {"LS": "LINE SEPARATOR", "PS": "PARAGRAPH SEPARATOR", "zero": "NULL", "template": "NULL",
          "eight": "DIGIT EIGHT", "nine": "DIGIT NINE"}


def rows():
    for k, q in QUOTES.items():
        yield k + "Empty", f"StringLiteral :: `{q}` `{q}`", EMPTY
    for k in QUOTES:
        node = k + "StringCharacter"
        yield k + "Join", f"{node}s :: {node} {node}s", (node, node + "s")
    for k, q in QUOTES.items():
        node = k + "StringCharacter :: "
        yield k + "Raw", node + raw(q), RAW
        for token in ("LS", "PS"):
            yield k + token, node + f"<{token}>", LABELS[token]
        yield k + "Continuation", node + "LineContinuation", EMPTY
    yield "zero", "EscapeSequence :: `0`", LABELS["zero"]
    yield "simple", "CharacterEscapeSequence :: SingleEscapeCharacter", (
        UNIT + " whose numeric value is determined by the |SingleEscapeCharacter| according to "
        f'<emu-xref href="#{TABLE}"></emu-xref>')
    yield "identity", "NonEscapeCharacter :: " + SHAPES["NonEscapeCharacter"][0], RAW
    mv = UNIT + " whose numeric value is the MV of |{}|"
    yield "legacy", f"EscapeSequence :: {LEGACY}", mv.format(LEGACY)
    for name, d in (("eight", "8"), ("nine", "9")):
        yield name, f"{DECIMAL} :: `{d}`", LABELS[name]
    for node in ("HexEscapeSequence", "Hex4Digits"):
        yield node, node + " :: " + SHAPES[node][0], mv.format(node)
    yield "braced", "UnicodeEscapeSequence :: " + SHAPES["UnicodeEscapeSequence"][1], ENCODE + "the MV of |CodePoint|"
    yield "template", "TemplateEscapeSequence :: `0`", LABELS["template"]


def values(text, section, origins):
    from source import table

    header = section.split("</dl>", 1)
    if (len(header) != 2 or section.count("<h1>") != 1 or "<h1>Static Semantics: SV ( ): a String</h1>" not in header[0]
            or section.count("<emu-grammar") != 22 or "<emu-alg" in section):
        raise ValueError("unexpected SV header or rules")
    before, sep, after = header[1].partition(table(text, TABLE))
    if not sep:
        raise ValueError("SV escape table is outside its clause")
    start = text.index(section)
    constants, backwards = {}, []
    origins["values"] = {}
    wanted = list(rows())
    for group, part, expected in (("first", before, wanted[:14]), ("last", after, wanted[14:])):
        if group == "last":
            part = part.removesuffix("</emu-clause>")
        items = list(re.finditer(r"<li>\s*The SV of <emu-grammar>([^<]+)</emu-grammar> is (.*?)\.\s*</li>", part, re.S))
        plain = re.sub(r"\s+", "", part)
        if (len(items) != len(expected) or plain != "<ul>" + "".join(re.sub(r"\s+", "", m[0]) for m in items) + "</ul>"
                or part.count("<li") != len(items) or part.count("</li>") != len(items)):
            raise ValueError(f"incomplete {group} list of SV rules")
        offset = start + section.index(part)
        for (name, grammar, meaning), item in zip(expected, items, strict=True):
            if " ".join(unescape(item[1]).split()) != grammar:
                raise ValueError(f"wrong SV production for {name}")
            expr = " ".join(item[2].split())
            origins["values"][name] = 1 + text.count("\n", 0, offset + item.start(1))
            if isinstance(meaning, tuple):
                if expr == CONCAT.format(*reversed(meaning)):
                    backwards.append(name)
                elif expr != CONCAT.format(*meaning):
                    raise ValueError(f"wrong SV operands for {name}")
            elif meaning in LABELS.values():
                match = re.fullmatch(UNIT + r" 0x([0-9a-fA-F]{4}) \(" + meaning + r"\)", expr)
                if not match:
                    raise ValueError(f"no code unit for {name}")
                constants[name] = int(match[1], 16)
            elif expr != meaning:
                raise ValueError(f"unsupported SV expression for {name}")
    return tuple(constants.items()), tuple(backwards)


def source(text):
    from source import clauses

    blocks, grammar = syntax_grammar.source(text, SHAPES, definition)
    sections = clauses(text, PROSE)
    group, = early_lists.groups(text, ERRORS, sections[ERRORS], detailed=True)
    test, = group.items
    strict = re.fullmatch(r"It is a Syntax Error if IsStrict\(this production\) is \*(true|false)\*\.", test.text)
    if group.production.text != f"EscapeSequence :: {LEGACY} {DECIMAL}" or not strict:
        raise ValueError("unexpected string literal early error")
    origins = {"grammar": grammar, "error": [group.production.first, test.last]}
    constants, backwards = values(text, sections[SV], origins)
    simple = escapes(text, origins)
    low, high, zero, places = legacy(text, origins)
    return blocks, origins, Rules(simple, low, high, zero, places, constants, backwards, strict[1] == "true")
