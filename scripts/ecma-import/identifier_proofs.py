"""Small spelling certificates shared by all of a name's grammatical uses."""
from identifier_cases import utf16
import unicode_id


def code(n):
    return f"Identifiers::code({n:#x})"


def points(s):
    return tuple(map(ord, s.decoded)) if s.decoded is not None else s.rejected


def label(ns):
    return "_".join(f"{n:x}" for n in ns)


def classes(spans, first, n):
    _, _, _, start, part = unicode_id.locate(spans, n)
    c = f"UTF16::point(CodeUnit::literal({n:#x}))" if n < 0x10000 else code(n)
    side = "left" if first else "right"
    target = "start_char" if first else "part_char"
    yes = (start or n in (36, 95)) if first else (part or n == 36)
    name = predicate(first, n)
    args = unicode_id.arguments(spans, n)
    yield f"    theorem {name}: Identifiers::{target}({c}) = {str(yes).lower()} {{"
    yield f"        Identifiers::classes({c}, {args}, Refl(), Refl()).{side}"
    yield "    }"


def predicate(first, n):
    return ("initial_" if first else "subsequent_") + f"{n:x}"


def word_proof(s, spans):
    ns = points(s)
    k = label(ns)
    good = s.decoded is not None
    narrow = all(n < 0x10000 for n in ns)
    if narrow:
        us = ", ".join(f"CodeUnit::literal({n:#x})" for n in ns)
        yield f"    fn us_{k} → List<CodeUnit> {{ [{us}] }}"
        cs = f"us_{k}.map(UTF16::point)"
    else:
        cs = "[" + ", ".join(map(code, ns)) + "]"
    yield f"    fn cs_{k} → List<JSCodePoint> {{ {cs} }}"
    ends = "" if good else " = false"
    yield f"    theorem legal_{k}: Identifiers::matches(cs_{k}){ends} {{"
    steps = [f"cs_{k}", "Identifiers::matches"]
    if narrow:
        steps[1:1] = [f"us_{k}", "List::map"]
    if len(ns) > 1:
        steps.append("List::all")
    steps.extend(dict.fromkeys(predicate(i == 0, n) for i, n in enumerate(ns)))
    yield f"        rw({', '.join(steps)});"
    yield "        Refl()"
    yield "    }"
    if good:
        values = list(utf16(s.decoded))
        yield f"    theorem units_{k}: units(cs_{k}) = {values} {{"
        if narrow:
            yield f"        compact(us_{k})"
        else:
            n, = ns
            hi, lo = values
            yield (f"        supplementary({code(n)}, {hi - 0xd800:#x}, {lo - 0xdc00:#x},"
                   f" {hi:#x}, {lo:#x}, by omega, Refl(), Refl(), Refl())")
        yield "    }"


def certificates(rows):
    spans = unicode_id.runs(unicode_id.pinned())
    names = dict.fromkeys(case.spelling for case in rows)
    # Evaluate a Unicode path just once per character and position.
    for first, n in dict.fromkeys((i == 0, n) for s in names for i, n in enumerate(points(s) or ())):
        yield from classes(spans, first, n)
    known = set()
    for s in names:
        ns = points(s)
        if ns and ns not in known:
            yield from word_proof(s, spans)
            known.add(ns)
        rhs = "None" if s.decoded is None else f"Some({list(utf16(s.decoded))})"
        if not ns:
            proof = "Refl()"
        elif s.rejected:
            proof = f"reject({s.term()}, cs_{label(ns)}, Refl(), legal_{label(ns)})"
        elif s.raw == s.decoded:
            proof = f"direct({s.term()}, Refl(), legal_{label(ns)}, units_{label(ns)})"
        else:
            proof = f"scanned({s.term()}, Refl(), legal_{label(ns)}, units_{label(ns)})"
        yield f"    theorem {s.label()}: spelling({s.term()}) = {rhs} {{ {proof} }}"
