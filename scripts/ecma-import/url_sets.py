"""Read ASCII ranges, noncharacters and the chain of URL percent-encode sets."""
import re

from web_source import plain
from web_steps import region, require

FORM = "application/x-www-form-urlencoded"
POINT = re.compile(r"U\+([0-9A-F]{4}) (\(.\)|SPACE|LEFT PARENTHESIS|RIGHT PARENTHESIS)")
NAMES = {" ": "SPACE", "(": "LEFT PARENTHESIS", ")": "RIGHT PARENTHESIS"}
ASCII = (
    "ASCII digit is a code point in the range {} to {}, inclusive. "
    "An ASCII upper hex digit is an ASCII digit or a code point in the range {} to {}, inclusive. "
    "An ASCII lower hex digit is an ASCII digit or a code point in the range {} to {}, inclusive. "
    "An ASCII hex digit is an ASCII upper hex digit or ASCII lower hex digit. "
    "An ASCII upper alpha is a code point in the range {} to {}, inclusive. "
    "An ASCII lower alpha is a code point in the range {} to {}, inclusive. "
    "An ASCII alpha is an ASCII upper alpha or ASCII lower alpha. "
    "An ASCII alphanumeric is an ASCII digit or ASCII alpha."
)


def paragraph(text, anchor, end="\n\n"):
    lines, data = region(text, anchor, end)
    return lines, plain(re.sub(r"<!--.*?-->", "", data, flags=re.S))


def point(token):
    n = int(token[1], 16)
    require(token[2], NAMES.get(chr(n), f"({chr(n)})"), "code point label")
    return n


def points(body):
    """Consume a list of single characters and closed intervals with their labels."""
    out = []
    while True:
        token = POINT.match(body)
        if not token:
            raise ValueError(f"expected a code point in {body!r}")
        low = high = point(token)
        body = body[token.end():]
        if body.startswith(" to "):
            end = POINT.match(body, 4)
            if not end or not body.startswith(", inclusive", end.end()):
                raise ValueError(f"malformed range in {body!r}")
            high = point(end)
            body = body[end.end() + len(", inclusive"):]
        if high < low or high > 127 or (out and low <= out[-1]):
            raise ValueError("expected increasing ASCII code points")
        out.extend(range(low, high + 1))
        if not body:
            return out
        if not body.startswith(", "):
            raise ValueError(f"expected a separator in {body!r}")
        body = body[2:].removeprefix("and ")


def infra(text):
    lines, data = paragraph(text, "<dfn export>ASCII digit<", "\n\n\n<h3 id=strings>")
    require(POINT.sub("{}", data), ASCII, "ASCII classes")
    values = [point(token) for token in POINT.finditer(data)]
    digit, upper_hex, lower_hex, upper, lower = [values[i:i + 2] for i in range(0, len(values), 2)]
    ascii_sets = {"lines": lines, "digit": digit, "alpha": [upper, lower], "hex": [upper_hex, lower_hex]}
    lines, data = paragraph(text, "<dfn export>C0 control<")
    match = re.fullmatch(r"C0 control is a code point in the range U\+0000 NULL to "
                         r"U\+([0-9A-F]+) INFORMATION SEPARATOR ONE, inclusive\.", data)
    if not match:
        raise ValueError("unexpected C0 range")
    controls = {"lines": lines, "last": int(match[1], 16)}
    lines, data = paragraph(text, "<dfn export>noncharacter<")
    match = re.fullmatch(r"noncharacter is a code point that is in the range U\+([0-9A-F]+) to "
                         r"U\+([0-9A-F]+), inclusive, or (.+)\.", data)
    if not match:
        raise ValueError("unexpected noncharacter definition")
    # Confirm the two plane endings in *all* 17 planes before compressing.
    ends = [f"U+{plane * 65536 + last:X}" for plane in range(17) for last in (65534, 65535)]
    require(match[3], ", ".join(ends[:-1]) + ", or " + ends[-1], "noncharacter list")
    return {"ascii": ascii_sets, "controls": controls,
            "noncharacters": {"lines": lines, "range": [int(match[1], 16), int(match[2], 16)],
                              "planeSize": 65536, "firstEnd": 65534}}


def url_points(text):
    lines, data = paragraph(text, '<dfn export lt="URL code point" id=url-code-points>')
    match = re.fullmatch(r"URL code points are ASCII alphanumeric, (.+), and code points in the range "
                         r"U\+([0-9A-F]+) to U\+([0-9A-F]+), inclusive, excluding surrogates and noncharacters\.", data)
    if not match:
        raise ValueError("unexpected URL code point definition")
    return {"lines": lines, "punctuation": points(match[1]),
            "unicode": [int(match[2], 16), int(match[3], 16)]}


def sets(text):
    lines, data = paragraph(text, "<dfn oldids=simple-encode-set>")
    pattern = r"C0 control percent-encode set is a percent-encode set consisting of C0 controls and all " \
              r"code points greater than U\+([0-9A-F]+) \(~\)\."
    match = re.fullmatch(pattern, data)
    if not match:
        raise ValueError("unexpected C0 percent-encode set")
    result = {"c0": {"lines": lines, "above": int(match[1], 16)}}
    parent = "C0 control"
    for child, anchor in [
            ("query", "<dfn>query percent-encode set"),
            ("path", "<dfn oldids=default-encode-set>"),
            ("userinfo", "<dfn oldids=userinfo-encode-set>"),
            ("component", "<dfn export>component percent-encode set"),
            (FORM, f"<dfn><code>{FORM}</code> percent-encode set")]:
        lines, data = paragraph(text, anchor)
        prefix = f"{child} percent-encode set is a percent-encode set consisting of the {parent} percent-encode set and "
        if not data.startswith(prefix) or not data.endswith("."):
            raise ValueError(f"unexpected {child} percent-encode set")
        result[child] = {"lines": lines, "extends": parent, "add": points(data[len(prefix):-1])}
        parent = child
    # This note is an independent cross-check on the computed complement.
    lines, data = paragraph(text, f"<p class=note>The <a><code>{FORM}</code> percent-encode set")
    prefix = f"The {FORM} percent-encode set contains all code points, except the ASCII alphanumeric, "
    if not data.startswith(prefix) or not data.endswith("."):
        raise ValueError("unexpected form exception list")
    result["exceptionNote"] = {"lines": lines, "besidesAlphanumerics": points(data[len(prefix):-1])}
    return result
