"""Propose boundaries for ByteText.stream. Both scan tactics recheck every byte."""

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

    def codes(self):
        """Use plain integers for repeated byte comparisons during replay."""
        return (f"({list(word)}, {list(after)})" for word, after in self.parts)

    def declarations(self, name, *, codes=False, plain=False, suffix="", text=None):
        """Generate inside a C namespace, alongside Expanded::<name>."""
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name), "invalid source label")
        require(re.fullmatch(r"[0-9]*", suffix), "invalid source suffix")
        text = text or "Expanded::" + name
        codes = codes or plain
        values = self.codes() if codes else (f"({quote(w)}, {quote(after)})" for w, after in self.parts)
        parts = ",\n            ".join(values)
        kind = "Source::ByteText::Codes::Pieces" if codes else "List<Source::Text × Source::Text>"
        tactic = "c_scan_codes" if codes else "c_scan"
        reader = "Source::ByteText::stream"
        if plain:
            tactic, reader = "c_tokens", "Source::tokens"
        words = ", ".join(quote(w) for w, _ in self.parts)
        return f"""    fn pieces{suffix} → {kind} {{
        [
            {parts}
        ]
    }}

    fn tokens{suffix} → List<Source::Text> {{ [{words}] }}

    theorem scanned{suffix}: {reader}.whole({text}) = Ok(tokens{suffix}) {{
        by {tactic}(pieces{suffix}, {quote(self.leading)})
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
