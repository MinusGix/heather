"""Source checks for the Web IDL / Infra / ECMAScript string boundary."""
import re

import web_source
from web_source import capture, contains, one, plain

PINS = {
    "ecma": web_source.PINS["ecma"],
    "infra": ("whatwg/infra", "c2d734035beca82816ad108e94051b6b2047c539", "infra.bs",
              "0499ed047fd209471b6f0f703bb693f4295ca7871a31591352297b4f87eda351"),
    "webidl": web_source.PINS["webidl"],
}


def span(source, start, end):
    if source.count(start) != 1:
        raise ValueError(f"expected exactly one {start}")
    i = source.index(start)
    j = source.index(end, i + len(start))
    return [source.count("\n", 0, i) + 1, source.count("\n", 0, j) + 1], plain(source[i:j])


def ecma(text):
    clause = "sec-ecmascript-language-types-string-type"
    lines, section = span(text, f'<emu-clause id="{clause}">', "</ul>")
    contains(text, "maximum length of 2<sup>53</sup> - 1 elements.")
    width, bits = one(r"zero or more (\d+)-bit unsigned integer values .*? maximum length of 2(\d+) - 1 elements\.",
                      section, "String representation").groups()
    high = one(r"inclusive interval from 0x(\w+) to 0x(\w+) \(defined by the Unicode Standard as a leading surrogate,",
               section, "leading surrogate")
    low = one(r"inclusive interval from 0x(\w+) to 0x(\w+) \(defined as a trailing surrogate,", section,
              "trailing surrogate")
    contains(section, "does not restrict the value of or relationships between these code units",
             "not a leading surrogate and not a trailing surrogate is interpreted as a code point with the same value.",
             "but is not part of a surrogate pair, is interpreted as a code point with the same value.",
             "a surrogate pair and is interpreted as a code point with the value "
             "(_c1_ - 0xD800) × 0x400 + (_c2_ - 0xDC00) + 0x10000.")
    return {"lines": lines, "unitBits": int(width), "lengthBits": int(bits),
            "lead": [int(x, 16) for x in high.groups()], "trail": [int(x, 16) for x in low.groups()],
            "single": "same value", "pair": "UTF16SurrogatePairToCodePoint"}


def infra(text):
    ranges, defs = span(text, "<h3 id=code-points>", "<p>A <dfn export>noncharacter")
    strings, convert = span(text, "<h3 id=strings>", "<div class=note>\n <p>The replaced surrogates")
    high, low = (one(rf"A {role} surrogate is a code point that is in the range U\+(\w+) to U\+(\w+), inclusive\.",
                     defs, role) for role in ("leading", "trailing"))
    limit = one(r"Unicode code point .*?in the range U\+0000 to U\+(\w+), inclusive\.", defs, "code point")
    contains(defs, "A surrogate is a leading surrogate or a trailing surrogate.",
             "A scalar value is a code point that is not a surrogate.")
    contains(convert, "A string is a sequence of 16-bit unsigned integers, also known as code units.",
             "A string can also be interpreted as containing code points, per the conversion defined in "
             "The String Type section of the JavaScript specification. [[!ECMA-262]]",
             "A scalar value string is a string whose code points are all scalar values.")
    replace = one(r"To convert input \(a string\) into a scalar value string, "
                  r"replace any surrogates in input with U\+(\w+) \(�\)\.$", convert, "replacement")
    return {"rangeLines": ranges, "stringLines": strings, "max": int(limit[1], 16),
            "lead": [int(x, 16) for x in high.groups()], "trail": [int(x, 16) for x in low.groups()],
            "decode": "The String Type", "replace": int(replace[1], 16)}


def webidl(text):
    dom, legacy = span(text, '<div id="js-to-DOMString"', "</div>")
    usv, scalar = span(text, '<div id="js-to-USVString"', "</div>")
    back, identity = span(text, '<div id="USVString-to-js"', "</div>")
    # Bikeshed links carry both a target and a display spelling.
    def steps(name, body):
        heading, *result = re.split(r" 1\. ", body)
        if not heading.endswith("to an IDL {{" + name + "}} value by running the following algorithm:"):
            raise ValueError(f"expected a {name} conversion")
        return result

    guard, call, units = steps("DOMString", legacy)
    if (guard != "If |V| is null and the conversion is to an IDL type [=extended attribute associated with|"
            "associated with=] the [{{LegacyNullToEmptyString}}] extended attribute, then return the {{DOMString}} "
            "value that represents the empty string."
            or call != "Let |x| be [=?=] ToString(|V|)."
            or units != "Return the IDL {{DOMString}} value that represents the same sequence of code units "
            "as the one the JavaScript String value |x| represents."):
        raise ValueError("unknown DOMString conversion")
    convert, result = steps("USVString", scalar)
    if (convert != "Let |string| be the result of [=converted to an IDL value|converting=] |V| to a {{DOMString}}."
            or result != "Return an IDL {{USVString}} value that is the result of [=string/convert|converting=] "
            "|string| to a sequence of [=scalar values=]."
            or identity != "The result of [=converted to a JavaScript value|converting=] an IDL {{USVString}} "
            "value |S| to a JavaScript value is |S|."):
        raise ValueError("unknown USVString conversion")
    return {"domLines": dom, "usvLines": usv, "toJSLines": back,
            "dom": ["LegacyNullToEmptyString", "? ToString", "same code units"],
            "usv": ["DOMString", "string/convert"], "toJS": "same string"}


def extract(inputs):
    return capture(inputs, PINS, {"ecma": ecma, "infra": infra, "webidl": webidl})
