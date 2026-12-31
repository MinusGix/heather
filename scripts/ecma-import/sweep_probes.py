"""Check the four identifier tests at every code point and summarize proved differences."""
from collections import Counter

from probe_results import OUT, check_bundle
from sweep_observations import profiles
from sweep_proofs import Run, equations, partition
from unicode_id import TOP, pinned, runs

LABELS = ("IdentifierStart", "IdentifierPart", "ID_Start", "ID_Continue")


def describe(tag):
    return " ".join(key for i, key in enumerate(LABELS) if tag & (1 << i)) or "none"


def model(spans):
    reference = bytearray(TOP)
    for s in spans:
        reference[s.lo:s.hi] = bytes([15 if s.starts else 10]) * (s.hi - s.lo)
    reference[36] |= 3
    reference[95] |= 1
    return bytes(reference)


def audit(spans, sections, groups):
    # Check the proposed partition independently, using the spans as a
    # flat array. In particular, each observed run must match the capture.
    reference = model(spans)
    n = 0
    for r in sections:
        if r.lo != n or not n < r.hi <= TOP:
            raise ValueError("incorrect sweep coverage")
        for value, column in zip((r.expected, *r.observed), (reference, *groups), strict=True):
            if column[n:r.hi] != bytes([value]) * (r.hi - n):
                raise ValueError(f"incorrect reading at U+{n:04X}")
        n = r.hi
    if n != TOP:
        raise ValueError("incomplete sweep coverage")


def differences(sections, i):
    """Coalesce adjacent disagreements that have the same pair of readings."""
    current = None
    for run in sections:
        actual = run.observed[i]
        if run.expected == actual:
            continue
        start = run.lo
        if current:
            if (current.hi, current.expected, current.observed) == (start, run.expected, (actual,)):
                start = current.lo
            else:
                yield current
        current = Run(start, run.hi, run.expected, (actual,))
    if current:
        yield current


def show(names, bad, detail):
    counts = Counter()
    for run in bad:
        counts[run.changes[0]] += run.hi - run.lo
    total = sum(counts.values())
    print(f"{', '.join(names)}: {TOP - total:,}/{TOP:,} agree. {total:,} points differ in {len(bad)} ranges.")
    if bad:
        for i, label in enumerate(LABELS):
            print(f"  {label}: {sum(n for mask, n in counts.items() if mask & (1 << i)):,} differences")
    for r in bad if detail else bad[:1]:
        print(f"  U+{r.lo:04X}..U+{r.hi - 1:04X}  model {r.expected:X}, observed {r.observed[0]:X}. "
              f"Changed {describe(r.changes[0])}.")


def check(samples, replay, *, detail=False, points=()):
    groups = profiles(samples)
    spans = runs(pinned())
    sections = list(partition(spans, groups))
    audit(spans, sections, groups)
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / "identifier_survey.hthr"
    path.write_text(equations(spans, sections), encoding="utf-8")
    check_bundle(path, replay)
    noun = "profile" if len(groups) == 1 else "profiles"
    print(f"Heather checked {len(sections):,} ranges covering U+0000..U+10FFFF and {len(groups)} distinct {noun}.")
    failures = 0
    for i, names in enumerate(groups.values()):
        bad = list(differences(sections, i))
        failures += bool(bad)
        print(f"Column {i + 1}", end="  ")
        show(names, bad, detail)
    for n in points:
        run = next(r for r in sections if r.lo <= n < r.hi)
        print(f"U+{n:04X} model: {describe(run.expected)}")
        for tag, names in zip(run.observed, groups.values(), strict=True):
            print(f"  {', '.join(names)}: {describe(tag)}")
    return failures
