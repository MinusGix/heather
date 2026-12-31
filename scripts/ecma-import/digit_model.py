"""Emit the digit and positional values, including both escape formulas."""
import digit_schema as g
from parameter_model import indent
from source import DIRECTORY

OUTPUT = DIRECTORY / "digit_values.hthr"


def glyph(c):
    if c.isdigit():
        return "D" + c
    return ("Upper" if c.isupper() else "Lower") + c.upper()


def types():
    def enum(name, tags):
        return "inductive " + name + " {\n" + indent("\n".join(t + "," for t in tags)) + "\n}"

    blocks = [enum("Radix", g.KINDS), enum("Glyph", map(glyph, g.GLYPHS)),
              enum("Digits", ("One(d: Glyph)", "Next(prefix: Digits, d: Glyph)", "Separated(prefix: Digits, d: Glyph)"))]
    return "namespace DigitValue {\n" + indent("\n\n".join(blocks)) + "\n}"


def definitions(info, prefix=""):
    def cases(arg, arms):
        lines = "\n".join(f"{tag} => {val}," for tag, val in arms)
        return "match " + arg + " {\n" + indent(lines) + "\n}"

    def allowed(letters):
        if letters == g.GLYPHS:
            return "true"
        return cases("d", [(glyph(c), "true") for c in letters] + [("_", "false")])

    def fn(head, expr):
        return "fn " + prefix + head + " {\n" + indent(expr) + "\n}"

    def weight(name, weights):
        args = "abcd"[:len(weights)]
        parts = [("" if w == 1 else f"{w} * ") + f"{prefix}digit({arg})"
                 for w, arg in zip(weights, args, strict=True)]
        return fn(f"{name}({', '.join(args)}: Glyph) → ℕ", " + ".join(parts))

    tags = [glyph(c) for c in g.GLYPHS]
    table = zip(tags, info.digits, strict=True)
    bases = zip(g.KINDS, info.bases, strict=True)
    valid = [(name, allowed(chars)) for name, chars in g.ALPHABETS.items()]
    alphabet = ", ".join(tags)
    scan = (f"let letters: List<Glyph> :=\n    [{alphabet}];\n"
            f"letters.find(λ d => {prefix}symbol(d) == n)")
    blocks = [
        fn("symbol(d: Glyph) → ℕ", cases("d", zip(tags, map(ord, g.GLYPHS), strict=True))),
        fn("recognize(n: ℕ) → Option<Glyph>", scan),
        fn("base(r: Radix) → ℕ", cases("r", bases)),
        fn("digit(d: Glyph) → ℕ", cases("d", table)),
        fn("allowed(r: Radix, d: Glyph) → Bool", cases("r", valid)),
        fn("accepts(r: Radix, sep: Bool, xs: Digits) → Bool", cases("xs", [
            ("One(d)", f"{prefix}allowed(r, d)"),
            ("Next(_, d) with (before)", f"before && {prefix}allowed(r, d)"),
            ("Separated(_, d) with (before)", f"sep && before && {prefix}allowed(r, d)"),
        ])),
        fn("value(r: Radix, xs: Digits) → ℕ", cases("xs", [
            ("One(d)", f"{prefix}digit(d)"),
            ("Next(_, d) with (before)", f"before * {prefix}base(r) + {prefix}digit(d)"),
            ("Separated(_, d) with (before)", f"before * {prefix}base(r) + {prefix}digit(d)"),
        ])),
        weight("byte", info.byte),
        weight("quad", info.quad),
    ]
    return {b.split("(", 1)[0].split()[1]: indent(b) for b in blocks}


def functions(info, prefix=""):
    return "namespace DigitValue {\n" + "\n\n".join(definitions(info, prefix).values()) + "\n}"


def shared(rules):
    inputs = {r.digits for r in rules if r.digits is not None}
    if len(inputs) != 1:
        raise ValueError("missing or conflicting digit rules at the escape operations")
    return inputs.pop()


def comparison(rules):
    from proof_groups import compare_group

    source = next(r for r in rules if r.digits is not None)
    return compare_group(source, functions(shared(rules), "candidate_"))
