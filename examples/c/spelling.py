"""Propose boundaries for ByteText.stream. Every byte is checked again by c_scan."""

from dataclasses import dataclass
import json
import re

from k1 import require


# Match the small post-preprocessing dialect in source/{byte_tokens,token}.hthr.
# A marker can span lines. Leave those inputs to the ordinary reader.
GAP = re.compile(rb"[ \t\r\n]*")
TOKEN = re.compile(rb"'\\0'|[A-Za-z_0-9]+|\+\+|\+=|--|->|[!<>=]=|&&|\|\||<<|>>|[^'\s]")


def quote(s):
    return "b" + json.dumps(s.decode("ascii"))


@dataclass(frozen=True)
class Proposal:
    leading: bytes
    parts: tuple[tuple[bytes, bytes], ...]

    def declarations(self, name):
        """Generate inside a C namespace, alongside Expanded::<name>."""
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name), "invalid source label")
        parts = ",\n            ".join(f"({quote(w)}, {quote(after)})" for w, after in self.parts)
        words = ", ".join(quote(w) for w, _ in self.parts)
        return f"""    fn pieces → List<Source::Text × Source::Text> {{
        [
            {parts}
        ]
    }}

    fn tokens → List<Source::Text> {{ [{words}] }}

    theorem scanned: Source::ByteText::stream.whole(Expanded::{name}) = Ok(tokens) {{
        by c_scan(pieces, {quote(self.leading)})
    }}"""

    def clear(self):
        """Only suggest the two parameters and the field. The grammar checks their roles."""
        require(len(self.parts) == 18, "expected a callback with a single field assignment")
        arg, status, member = (quote(self.parts[i][0]) for i in (5, 8, 13))
        return f"by c_clear_handler({arg}, {status}, {member}, scanned)"


def propose(data):
    require(re.fullmatch(rb"[\x20-\x7e\r\n\t]*", data), "expected a printable ASCII fragment")
    require(b"\n#" not in data, "leave line markers to the ordinary reader")
    leading = GAP.match(data)[0]
    parts = []
    i = len(leading)
    while i < len(data):
        word = TOKEN.match(data, i)
        require(word, f"unsupported token at byte {i}")
        gap = GAP.match(data, word.end())
        parts.append((word[0], gap[0]))
        i = gap.end()
    return Proposal(leading, tuple(parts))
