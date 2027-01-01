"""Translate the unnumbered SV, escape table, octal and early error rules.

The grammar is checked before selecting these projected constructors.
The two list alternatives with an absent tail use the chain rule.
"""
import digit_model
import sv_schema as g
from parameter_model import indent
from source import DIRECTORY

TABLES = DIRECTORY / "string_tables.hthr"
OUTPUT = DIRECTORY / "string_values.hthr"

SIMPLE = ("SingleQuote", "DoubleQuote", "Backslash", "Backspace", "FormFeed", "Newline",
          "CarriageReturn", "Tab", "VerticalTab")


def cases(arg, arms):
    lines = "\n".join(f"{tag} => {val}," for tag, val in arms)
    return "match " + arg + " {\n" + indent(lines) + "\n}"


def table(labels, values):
    return cases("x", zip(labels, values, strict=True))


def fn(prefix, head, expr):
    return indent("fn " + prefix + head + " {\n" + indent(expr) + "\n}")


def unit(n):
    return f"CodeUnit::literal({n})"


def definitions(info, prefix=""):
    def emit(head, expr):
        return fn(prefix, head, expr)

    def digits(node):
        return [s.strip("`") for s in g.SHAPES[node][0].split()]

    def tags(node, letter):
        return [letter + d for d in digits(node)]

    def reader(name, tags, kind, code):
        body = (f"let letters: List<{kind}> :=\n    [{', '.join(tags)}];\n"
                f"letters.find(λ d => {code} == n)")
        return emit(f"{name}(n: ℕ) → Option<{kind}>", body)

    def weight(i, first):
        args = [f"{prefix}{first}(a)", f"{prefix}octit(b)", f"{prefix}octit(c)"]
        return " + ".join(f"{w} * {a}" if w != 1 else a for w, a in zip(info.weights[i], args))

    lo, hi = tags("ZeroToThree", "L"), tags("FourToSeven", "H")
    glyphs = [("Small(" + tag + ")", "DigitValue::Glyph::" + digit_model.glyph(d))
              for tag, d in zip(lo, digits("ZeroToThree"), strict=True)]
    glyphs.extend(("Large(" + tag + ")", "DigitValue::Glyph::" + digit_model.glyph(d))
                  for tag, d in zip(hi, digits("FourToSeven"), strict=True))
    return {
        "delimiter": emit("delimiter(x: Quote) → ℕ", table(g.QUOTES, map(ord, g.QUOTES.values()))),
        "simple_char": emit("simple_char(x: Simple) → ℕ", table(SIMPLE, map(ord, g.SIMPLE))),
        "scan_simple": reader("scan_simple", SIMPLE, "Simple", f"{prefix}simple_char(d)"),
        "simple": emit("simple(x: Simple) → CodeUnit", table(SIMPLE, map(unit, info.simple))),
        "low": emit("low(x: Low) → ℕ", table(lo, info.low)),
        "high": emit("high(x: High) → ℕ", table(hi, info.high)),
        "glyph": emit("glyph(x: Octit) → DigitValue::Glyph", cases("x", glyphs)),
        "scan_octit": reader("scan_octit", [t for t, _ in glyphs], "Octit", f"DigitValue::symbol({prefix}glyph(d))"),
        "octit": emit("octit(d: Octit) → ℕ", f"DigitValue::digit({prefix}glyph(d))"),
        "octal": emit("octal(x: Old) → ℕ", cases("x", [
            ("LegacyZero", info.zero),
            ("OneOctal(d, _)", f"{prefix}octit(d)"),
            ("TwoLow(a, b)", weight(0, "low")),
            ("TwoHigh(a, b)", weight(1, "high")),
            ("Three(a, b, c)", weight(2, "low")),
        ])),
    }


def values(info, prefix=""):
    def emit(head, expr):
        return fn(prefix, head, expr)

    constants = dict(info.constants)

    def separator(token):
        return cases("q", ((q, "[" + unit(constants[q + token]) + "]") for q in g.QUOTES))

    def join(q):
        first = prefix + "part(q, t)"
        return "more ++ " + first if q + "Join" in info.backwards else first + " ++ more"

    suffix = cases("tail", [("[]", prefix + "part(q, t)"), ("[_, .._]", cases("q", ((q, join(q)) for q in g.QUOTES)))])
    guard = ("" if info.strict else "! ") + "Strict::is_strict(code)"
    return {
        "zero": emit("zero(which: Zero) → CodeUnit", cases("which", [
            ("StringZero", unit(constants["zero"])), ("TemplateZero", unit(constants["template"]))])),
        "part": emit("part(q: Quote, p: Part) → List<CodeUnit>", cases("p", [
            ("Raw(c)", "UTF16::encode(c)"),
            ("LineSeparator", separator("LS")),
            ("ParagraphSeparator", separator("PS")),
            ("Continuation(_)", "[]"),
            ("SimpleEscape(x)", f"[{prefix}simple(x)]"),
            ("Identity(c)", "UTF16::encode(c)"),
            ("NullEscape", f"[{prefix}zero(StringZero)]"),
            ("Legacy(x)", "[octal_unit(x)]"),
            ("Eight", "[" + unit(constants["eight"]) + "]"),
            ("Nine", "[" + unit(constants["nine"]) + "]"),
            ("HexByte(a, b)", "[byte_unit(a, b)]"),
            ("Fixed(a, b, c, d)", "[DigitValue::unit(a, b, c, d)]"),
            ("Braces(ds, _, fits)", "UTF16::encode(Restricted::mk(DigitValue::value(Hex, ds), fits))"),
        ])),
        "value": emit("value(q: Quote, xs: List<Part>) → List<CodeUnit>", cases("xs", [
            ("[]", "[]"), ("[t, ..tail] with (more)", suffix)])),
        "sv": emit("sv(t: Literal) → List<CodeUnit>", prefix + "value(t.quote, t.body)"),
        "early": emit("early(code: Strict::Code, p: Part) → Bool", cases("p", [
            ("Legacy(_)", guard), ("Eight", guard), ("Nine", guard), ("_", "false")])),
        "rejected": emit("rejected(code: Strict::Code, t: Literal) → Bool",
                         f"t.body.any(λ p => {prefix}early(code, p))"),
    }


def blocks(info, prefix=""):
    for path, defs in ((TABLES, definitions), (OUTPUT, values)):
        for name, body in defs(info, prefix).items():
            yield path, name, body


def functions(info, path=None, prefix=""):
    contents = [b for owner, _, b in blocks(info, prefix) if path is None or path == owner]
    return "namespace StringLiteral {\n" + "\n\n".join(contents) + "\n}"


def shared(rules):
    inputs = {r.strings for r in rules if r.strings is not None}
    if len(inputs) != 1:
        raise ValueError("missing or conflicting StringLiteral value rules")
    return inputs.pop()


def comparison(rules):
    from proof_groups import compare_group

    source = next(r for r in rules if r.strings is not None)
    return compare_group(source, functions(shared(rules), prefix="candidate_"))
