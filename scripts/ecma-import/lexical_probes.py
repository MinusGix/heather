"""Certify the declaration tree, name sequence and each compilation prediction."""
from dataclasses import replace

from identifier_cases import Case as NameCase, utf16
from identifier_probes import compile_modules, facts, label as flags, prelude as names
from lexical_cases import Word, cases, label
from probe_results import Probe, bit, prove


def decode(row):
    if row not in (["syntax"], ["compiled"]):
        raise ValueError(f"expected the result of a syntax check, got {row}")
    return row == ["compiled"]


def validity(case):
    return f"valid_{case.keyword.term()}_{label(case.tree)}"


def repeat(tree):
    """Give the kernel the two positions of a collision. Every Inr skips
    one binding, first in Dup and then in the tail's membership proof."""
    seen = {}
    for i, name in enumerate(tree.names()):
        if name in seen:
            first = seen[name]
            tail = "Inr(" * (i - first - 1) + "Inl(Refl())" + ")" * (i - first - 1)
            return "Inr(" * first + f"Inl({tail})" + ")" * first
        seen[name] = i
    return None


def prelude(rows):
    words = dict.fromkeys(x for case in rows for x in case.tree.bindings())
    yield from names([NameCase(word.spelling, rows[0].use) for word in words])
    for word in words:
        s = word.spelling
        units = ", ".join(f"CodeUnit::literal({u:#x})" for u in utf16(s.decoded))
        yield f"    fn {word.label()} → Leaf {{"
        yield f"        ⟨{s.term()}, JSString::units([{units}]),"
        yield f"            {facts(s.decoded)}, {s.label()}, {flags(s.decoded)}⟩"
        yield "    }"

    for tree in dict.fromkeys(c.tree for c in rows):
        leaves = ", ".join(x.label() for x in tree.bindings())
        yield f"    fn {label(tree)} → ListSource {{"
        yield f"        ⟨{tree.term(Word.term)}, [{leaves}], Refl()⟩"
        yield "    }"

    emitted = set()
    for case in rows:
        key = validity(case)
        if key not in emitted:
            emitted.add(key)
            check = f"Lexical::valid({case.keyword.term()}, {label(case.tree)}.tree)"
            proof = "Refl()"
            if witness := repeat(case.tree):
                proof = f"collision({case.keyword.term()}, {label(case.tree)}, {witness})"
            yield f"    theorem {key}: {check} = {bit(case.valid())} {{ {proof} }}"


def certificate(case):
    args = f"{case.use.context()}, {case.keyword.term()}, {label(case.tree)}, {validity(case)}"
    return [f"    {{ rw(declaration({args})); Refl() }}"]


PROBE = Probe("lexical_scripts", "identifier", "lexical_probe", "IdentifierProbe",
              prelude=prelude, certificate=certificate)
MODULE = replace(PROBE, name="lexical_modules", prefix="identifiermodule")


def observe_modules(engine, prefix, inputs, decode_row):
    if prefix != MODULE.prefix or inputs != cases(True):
        raise ValueError("expected the generated lexical modules")
    return compile_modules(engine, inputs, decode_row)

def check(inputs, observations, replay, *, detail=False, module=False):
    if inputs != cases(module) or not observations:
        raise ValueError("expected the lexical suite and at least one engine")

    def result(ok):
        return "Compiled" if ok else "SyntaxError"

    answers = {engine: {c: decode(row) for c, row in zip(inputs, rows, strict=True)}
               for engine, rows in observations.items()}
    expected = {case: case.proposed() for case in inputs}
    disagreements = [(c, result(not y)) for c, y in expected.items() if any(data[c] != y for data in answers.values())]
    kind = "modules" if module else "function bodies"
    print(f"{len(inputs)} {kind} per engine, {sum(expected.values())} predicted to compile.", flush=True)
    prove(MODULE if module else PROBE, [(c, result(y)) for c, y in expected.items()], disagreements, replay)
    print(f"Proved {len(disagreements)} distinct differences.")
    for engine, data in answers.items():
        bad = [c for c, y in expected.items() if data[c] != y]
        print(f"{engine}: {len(inputs)-len(bad)}/{len(inputs)} agree.")
        for c in bad if detail else bad[:3]:
            print(f"  {c}  predicted {result(expected[c])}, observed {result(data[c])}")
    return bool(disagreements)
