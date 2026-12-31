"""Produce one Heather proof covering all observations, including Unicode gaps."""
from dataclasses import dataclass

from probe_results import bit
import unicode_id
from unicode_id import TOP


@dataclass(frozen=True)
class Run:
    lo: int
    hi: int
    expected: int
    observed: tuple[int, ...]

    @property
    def changes(self):
        return tuple(self.expected ^ tag for tag in self.observed)


def partition(spans, columns):
    """Split at every observed change, model interval and grammar exception."""
    cuts = {0, 36, 37, 95, 96, TOP}
    n = 0
    while n < TOP:
        _, lo, end, _, _ = unicode_id.locate(spans, n)
        if not lo == n < end <= TOP:
            raise ValueError("gap or overlap in identifier intervals")
        cuts.add(end)
        n = end
    for column in columns:
        cuts.update(i for i, tag in enumerate(column) if i and tag != column[i - 1])
    edges = sorted(cuts)
    for lo, hi in zip(edges, edges[1:]):
        _, _, end, start, part = unicode_id.locate(spans, lo)
        if hi > end:
            raise ValueError("crossed a Unicode interval")
        expected = (15 if start else 10 if part else 0) | (3 if lo == 36 else 1 if lo == 95 else 0)
        yield Run(lo, hi, expected, tuple(column[lo] for column in columns))


def leaf(spans, run, row):
    path, a, b, start, part = unicode_id.locate(spans, run.lo)
    args = f"{path}, ⟨{a:#x}, {b:#x}, {start}, {part}⟩".lower()
    d, u = run.lo == 36, run.lo == 95
    if (a, b) == (run.lo, run.hi) and not (d or u):
        return f"whole({args}, {row}, Refl(), Refl(), Refl(), Refl())"
    low = f"le_refl({a:#x})" if run.lo == a else "by omega"
    high = f"le_refl({b:#x})" if run.hi == b else "by omega"
    return (f"section({args}, {bit(d)}, {bit(u)}, {row}, Refl(), {low}, {high}, "
            "Refl(), Refl(), Refl())")


def label(tag):
    return f"bits_{tag:x}"


def labels(tags):
    return "[" + ", ".join(map(label, tags)) + "]"


def equations(spans, runs):
    width = len(runs[0].observed)
    lines = ["import identifier_coverage;", "", "namespace IdentifierSweep {"]
    tags = {tag for r in runs for tag in (r.expected, *r.observed, *r.changes)}
    for tag in sorted(tags):
        bits = ", ".join(bit(bool(tag & (1 << k))) for k in range(4))
        lines.append(f"    priv fn {label(tag)} → Reading {{ ⟨{bits}⟩ }}")
    names = {}
    for run in runs:
        key = run.expected, run.observed, run.changes
        if key not in names:
            name = f"answer_{len(names)}"
            names[key] = name
            lines.extend([f"    priv fn {name} → Row({width}) {{",
                          f"        ⟨{label(run.expected)}, {labels(run.observed)}, {labels(run.changes)}, Refl(), Refl()⟩",
                          "    }"])

    def node(part, depth):
        if len(part) == 1:
            r = part[0]
            return leaf(spans, r, names[r.expected, r.observed, r.changes])
        i = len(part) // 2
        left = node(part[:i], depth + 1)
        right = node(part[i:], depth + 1)
        body = f"join({part[i].lo:#x},\n{left},\n{right})"
        # Evaluating each path unfolds part of the Unicode tree. Name
        # the pairs separately to bound this work per kernel declaration.
        if depth % 3 and len(part) > 2:
            return body
        name = f"group_{part[0].lo:x}_{depth}" if depth else "survey"
        lines.extend([f"    fn {name} → Cover({width}, {part[0].lo:#x}, {part[-1].hi:#x}) {{",
                      "        " + body.replace("\n", "\n        "), "    }"])
        return name

    root = node(runs, 0)
    lines.extend(["", "    theorem observations(c: JSCodePoint):",
                  f"        model(c) = {root}.row(c.value).expected ∧ {root}.row(c.value).observed.len() = {width}",
                  f"            ∧ {root}.row(c.value).observed.map(change(model(c))) = {root}.row(c.value).changes",
                  f"    {{ exact({root}, c) }}", "}", ""])
    return "\n".join(lines)
