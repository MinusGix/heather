"""Check each prediction and each distinct disagreement in Heather."""
from shell_tests import module_results
from identifier_cases import RULES, cases, utf16
from identifier_proofs import certificates
from probe_results import Probe, bit, prove


def decode(case, row):
    if row == ["syntax"]:
        return ("syntax",)
    if case.use and row == ["compiled"]:
        return ("compiled",)
    if (not case.use and isinstance(row, list) and len(row) == 2 and row[0] == "key"
            and isinstance(row[1], list) and 0 < len(row[1]) <= len(case.spelling.raw.encode("utf-16-le")) // 2
            and all(type(n) is int and 0 <= n <= 65535 for n in row[1])):
        return "key", tuple(row[1])
    raise ValueError(f"invalid observation at {case}: {row}")


def result(value):
    if value[0] == "key":
        return f"Key({list(value[1])})"
    return {"compiled": "Compiled", "syntax": "SyntaxError"}[value[0]]


def label(word):
    return "flags_" + word.encode("utf-8").hex()


def facts(word):
    flags = (word == "yield", word == "await", word in RULES.reserved,
             word in RULES.strict, word in RULES.binding)
    return "IdentifierUse::Facts::mk(" + ", ".join(map(bit, flags)) + ")"


def prelude(rows):
    # Prove decoding once per spelling, then classify once per distinct
    # decoded name. No decision depends on the engines agreeing.
    yield from certificates(rows)
    for word in dict.fromkeys(case.spelling.decoded for case in rows if case.use):
        rhs = facts(word)
        yield f"    theorem {label(word)}: IdentifierUse::facts({list(utf16(word))}) = {rhs} {{ Refl() }}"


def certificate(case):
    text, use = case.spelling, case.use
    if not use:
        fn = "invalid" if text.decoded is None else "key"
        return [f"    {{ {fn}({text.label()}) }}"]
    summary = f"role({use.context()}, {use.role}, {text.label()}, {label(text.decoded)})"
    return [f"    {{ rw({summary}); Refl() }}"]


PROBE = Probe("identifier_readings", "identifier", "identifier_certificates", "IdentifierProbe",
              prelude=prelude, certificate=certificate)


MODULE = Probe("identifier_modules", "identifiermodule", "identifier_certificates", "IdentifierProbe",
               prelude=prelude, certificate=certificate)


def observe_modules(engine, prefix, inputs, decode_row):
    """Compile actual modules in each shell. Use relative local files to
    make the same dynamic import work in QuickJS, SpiderMonkey and Node."""
    if prefix != MODULE.prefix or inputs != cases(True):
        raise ValueError("expected the generated identifier modules")
    return compile_modules(engine, inputs, decode_row)


def compile_modules(engine, inputs, decode_row):
    sources = []
    for case in inputs:
        kind, body = case.input()
        if kind != "module":
            raise ValueError("expected a module")
        sources.append(body)
    return list(map(decode_row, module_results(engine, sources)))


def check(inputs, observations, replay, *, detail=False, module=False):
    if inputs != cases(module) or not observations:
        raise ValueError("expected the identifier suite and at least one engine")
    answers = {name: {c: decode(c, row) for c, row in zip(inputs, rows, strict=True)}
               for name, rows in observations.items()}
    expected = {c: c.proposed() for c in inputs}
    disagreements = {(c, samples[c]): None for c, target in expected.items()
                     for samples in answers.values() if samples[c] != target}
    if module:
        print(f"{len(inputs)} modules per engine.", flush=True)
    else:
        properties = sum(not c.use for c in inputs)
        print(f"{len(inputs)} checks per engine. {properties} property keys, {len(inputs) - properties} syntactic uses.",
              flush=True)
    prove(MODULE if module else PROBE, [(c, result(x)) for c, x in expected.items()],
              [(c, result(x)) for c, x in disagreements], replay)
    print(f"Proved {len(disagreements)} distinct differences.")
    for engine, samples in answers.items():
        bad = [(c, target, samples[c]) for c, target in expected.items() if samples[c] != target]
        syntax = sum(("syntax",) in (target, actual) for _, target, actual in bad)
        print(f"{engine}: {len(inputs) - len(bad)}/{len(inputs)} agree. "
              f"{syntax} syntax and {len(bad) - syntax} key differences.")
        for case, target, actual in bad if detail else bad[:1]:
            print(f"  {case}\n  model {result(target)}, engine {result(actual)}")
    return len(disagreements)
