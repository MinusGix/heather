"""Read the integer conversions in the pinned Bikeshed source for Web IDL."""
import re

from web_source import PINS as SOURCES, capture, plain
from web_steps import read, region, require


PINS = {"webidl": SOURCES["webidl"]}
TYPES = ("byte", "octet", "short", "unsigned short", "long", "unsigned long",
         "long long", "unsigned long long")


def normalize(fragment):
    # Superscripts are part of the expression. Stripping all tags would
    # confuse 2^53 with 253. Keep the Bikeshed variables and links distinct.
    return plain(fragment.replace("<sup>", "^(").replace("</sup>", ")"))


def ordered(body):
    """Split a Bikeshed 1. list, retaining order, nesting and all continuations."""
    items = {}
    path = []
    for line in body.splitlines():
        if not line.strip():
            continue
        if not (match := re.fullmatch(r"( +)1\.  (\S.*)", line)):
            if not path or not line.startswith(" " * (4 * len(path) + 4)) or re.match(r"^\s*\d+\.", line):
                raise ValueError(f"unexpected integer conversion line: {line}")
            items[address] += " " + line.strip()
            continue
        depth, extra = divmod(len(match[1]), 4)
        if extra or depth > len(path) + 1:
            raise ValueError(f"unexpected indentation: {line}")
        path = (path + [0])[:depth]
        path[-1] += 1
        address = ".".join(map(str, path))
        items[address] = match[2]
    return {address: normalize(text) for address, text in items.items()}


def read_op(source, name, parameters):
    lines, raw = region(source, f'<dfn lt="{name}" abstract-op>', "</div>")
    header, body = raw.split("\n", 1)
    require(normalize(header), f"{name}({parameters}):", f"{name} signature")
    return {"lines": lines, "steps": ordered(body)}


def read_type(source, name):
    slug = name.replace(" ", "-")
    start = f'<div id="js-to-{slug}" algorithm="convert a JavaScript value to {name}">'
    lines, raw = region(source, start, "</div>")
    intro, body = raw.split("    1.  ", 1)
    require(normalize(intro), "A JavaScript value |V| is [=converted to an IDL value|converted=] "
            "to an IDL {{" + name + "}} value by running the following algorithm:", f"input to {name}")
    back_lines, back = region(source, f'<p id="{slug}-to-js">', "</p>")
    return {"lines": lines, "steps": ordered("    1.  " + body),
            "resultLines": back_lines, "result": normalize(back)}


def idl_facts(source):
    lines, intro = region(source, '<h4 id="js-integer-types"', '<h5 id="js-byte"')
    attrs = {}
    for attr in ("Clamp", "EnforceRange"):
        span, rules = region(source, "A type annotated with the [{{" + attr + "}}] extended attribute",
                             "A type that is not a")
        attrs[attr] = {"lines": span, "rule": normalize(rules)}
    return {"lines": lines, "conventions": normalize(intro), "attributes": attrs,
            "types": {name: read_type(source, name) for name in TYPES},
            "IntegerPart": read_op(source, "IntegerPart", "|n|"),
            "ConvertToInt": read_op(source, "ConvertToInt", "|V|, |bitLength|, |signedness|")}


def extract(inputs):
    return capture(inputs, PINS, {"webidl": idl_facts})


def caller(name, entry):
    call = read(entry["steps"], {
        "1": re.compile(r'Let \|x\| be \[=\?=\] ConvertToInt\(\|V\|, (?P<width>\d+), "(?P<sign>un)?signed"\)\.'),
        "2": "Return the IDL {{" + name + "}} value that represents the same numeric value as |x|.",
    })
    return int(call["width"]), call["sign"] is None


def readback(name, text, width, signed, precision):
    prefix = "The result of [=converted to a JavaScript value|converting=] an IDL {{" + name + "}} "
    body = text.replace("[=convert to ", "[=converted to ")
    prefix += "value to a JavaScript value is a Number "
    if width < 64:
        lo = -(2 ** (width - 1)) if signed else 0
        hi = 2 ** (width - signed) - 1
        expected = ("that represents the same numeric value as the IDL {{" + name +
                    "}} value. The Number value will be an integer in the range " +
                    f"[{lo}, {hi}].".replace("-", "−"))
    else:
        unit = f"2^({precision})"
        test = (f"in the range [−{unit} + 1, {unit} − 1]" if signed else
                f"less than or equal to {unit} − 1")
        expected = ("value that represents the closest numeric value to the {{" + name +
                    "}}, choosing the numeric value with an even significand if there are two "
                    "[=equally close values=]. If the {{" + name + "}} is " + test +
                    ", then the Number will be able to represent exactly the same value as the {{" + name + "}}.")
    require(body, prefix + expected, f"{name} to JavaScript")


def checked(facts):
    require(facts["conventions"], "Integer types Mathematical operations used in this section, "
            "including those defined in [[ecmascript#sec-algorithm-conventions]], are to be understood "
            "as computing exact mathematical results on mathematical real numbers. In effect, where x "
            "is a Number value, “operating on x” is shorthand for “operating on the mathematical real "
            "number that represents the same numeric value as x”.", "integer conventions")
    for name in ("Clamp", "EnforceRange"):
        require(facts["attributes"][name]["rule"], "A type annotated with the [{{" + name +
                "}}] extended attribute must not appear in a [=read only=] attribute. A type must not be "
                "[=extended attributes associated with|associated with=] both the [{{Clamp}}] and "
                "[{{EnforceRange}}] extended attributes.", "exclusive conversion mode")
    read(facts["IntegerPart"]["steps"], {
        "1": "Let |r| be floor(abs(|n|)).",
        "2": "If |n| < 0, then return -1 × |r|.",
        "3": "Otherwise, return |r|.",
    })
    op = read(facts["ConvertToInt"]["steps"], {
        "1": re.compile(r"If \|bitLength\| is (?P<wide>\d+), then:"),
        "1.1": re.compile(r"Let \|upperBound\| be 2\^\((?P<precision>\d+)\) − 1\."),
        "1.2": 'If |signedness| is "unsigned", then let |lowerBound| be 0.',
        "1.3": re.compile(r"Otherwise let \|lowerBound\| be −2\^\((?P<negative>\d+)\) \+ 1\. "
                          r"Note: this ensures \{\{long long\}\} types \[=extended attribute associated with"
                          r"\|associated with=\] \[\{\{EnforceRange\}\}\] or \[\{\{Clamp\}\}\] "
                          r"\[=extended attributes=\] are representable in JavaScript's \[=Number type=\] "
                          r"as unambiguous integers\."),
        "2": 'Otherwise, if |signedness| is "unsigned", then:',
        "2.1": "Let |lowerBound| be 0.",
        "2.2": "Let |upperBound| be 2^(|bitLength|) − 1.",
        "3": "Otherwise:",
        "3.1": "Let |lowerBound| be -2^(|bitLength| − 1).",
        "3.2": "Let |upperBound| be 2^(|bitLength| − 1) − 1.",
        "4": "Let |x| be [=?=] ToNumber(|V|).",
        "5": "If |x| is −0, then set |x| to +0.",
        "6": "If the conversion is to an IDL type [=extended attribute associated with|associated with=] "
             "the [{{EnforceRange}}] [=extended attribute=], then:",
        "6.1": "If |x| is NaN, +∞, or −∞, then [=JavaScript/throw=] a {{TypeError}}.",
        "6.2": "Set |x| to IntegerPart(|x|).",
        "6.3": "If |x| < |lowerBound| or |x| > |upperBound|, then [=JavaScript/throw=] a {{TypeError}}.",
        "6.4": "Return |x|.",
        "7": "If |x| is not NaN and the conversion is to an IDL type [=extended attribute associated "
             "with|associated with=] the [{{Clamp}}] [=extended attribute=], then:",
        "7.1": "Set |x| to min(max(|x|, |lowerBound|), |upperBound|).",
        "7.2": "Round |x| to the nearest integer, choosing the even integer if it lies halfway between "
               "two, and choosing +0 rather than −0.",
        "7.3": "Return |x|.",
        "8": "If |x| is NaN, +0, +∞, or −∞, then return +0.",
        "9": "Set |x| to IntegerPart(|x|).",
        "10": "Set |x| to |x| [=modulo=] 2^(|bitLength|).",
        "11": 'If |signedness| is "signed" and |x| ≥ 2^(|bitLength| − 1), then return |x| − 2^(|bitLength|).',
        "12": "Otherwise, return |x|.",
    })
    wide, precision = int(op["wide"]), int(op["precision"])
    require((wide, precision, int(op["negative"])), (64, 53, 53), "binary64 bounds")
    require(tuple(facts["types"]), TYPES, "integer types")
    table = {}
    for name, entry in facts["types"].items():
        width, signed = caller(name, entry)
        readback(name, entry["result"], width, signed, precision)
        table[name] = (width, signed)
    require(set(table.values()), {(w, s) for w in (8, 16, 32, wide) for s in (False, True)},
            "integer widths and signedness")
    return table, wide, precision
