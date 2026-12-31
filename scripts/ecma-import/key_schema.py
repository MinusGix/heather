"""Read the adjacent property-name and index definitions in ECMAScript's Object type."""
from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Bounds:
    integer_bits: int
    array_bits: int


def definitions(text):
    selected = []
    for anchor in ("property-key", "integer-index"):
        marker = f'<dfn id="{anchor}"'
        found = re.findall(rf"^ *<p>[^\n]*{marker}[^\n]*</p>$", text, re.M)
        if len(found) != 1 or text.count(marker) != 1:
            raise ValueError(f"expected exactly one {anchor} definition")
        selected.append(found[0])
    if not re.search(re.escape(selected[0]) + r"\n+" + re.escape(selected[1]), text):
        raise ValueError("expected adjacent property key and index definitions")
    return "\n".join(p.strip() for p in selected)


def read(text):
    keys, indices = definitions(text).splitlines()
    # ES2025 has no plural variant on property name.
    keys = keys.replace('id="property-name" variants="property names"', 'id="property-name"')
    if keys != ('<p>The properties of an object are uniquely identified using property keys. '
                'A <dfn id="property-key" variants="property keys" oldids="sec-ispropertykey">property key</dfn> '
                'is either a String or a Symbol. All Strings and Symbols, including the empty String, are valid '
                'as property keys. A <dfn id="property-name">property name</dfn> is a property key that is a String.</p>'):
        raise ValueError("review property name and property key definitions")
    def interval(offset):
        return (re.escape(" _n_ such that CanonicalNumericIndexString(_n_) returns an integral Number "
                          "in the inclusive interval from *+0*<sub>𝔽</sub> to 𝔽(2<sup>")
                + r"([1-9][0-9]?)" + re.escape(f"</sup> - {offset})."))
    pattern = (re.escape('<p>An <dfn id="integer-index" variants="integer indices,integer-indexed">integer index</dfn> '
                         'is a property name') + interval(1)
               + re.escape(' An <dfn id="array-index" variants="array indices">array index</dfn> is an integer index')
               + interval(2) + "</p>")
    matched = re.fullmatch(pattern, indices)
    if not matched or matched.groups() != ("53", "32"):
        raise ValueError("review CanonicalNumericIndexString and the two inclusive index bounds")
    return Bounds(*map(int, matched.groups()))
