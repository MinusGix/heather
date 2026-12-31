"""Compare the same programs under core, web and amended declaration rules."""
from dataclasses import dataclass, replace
import json

from identifier_probes import compile_modules
from lexical_probes import decode
from probe_results import Probe, bit, prove
from conflict_cases import POLICIES, Case, cases
from source_terms import definitions


@dataclass(frozen=True)
class Reading:
    number: int
    case: Case
    policy: str

    def term(self):
        return f"sample_{self.number}.accept({self.policy})"

    def __str__(self):
        return f"{self.policy} {self.case}"


def prelude(rows):
    programs = {}
    for r in rows:
        if programs.setdefault(r.number, r.case) != r.case:
            raise ValueError("inconsistent scope input")
    lines, labels = definitions(t for c in programs.values() for t in c.args)
    yield from lines
    for number, c in programs.items():
        goal, body = map(json.dumps, c.input())
        yield f"    fn sample_{number} → Sample {{ {c.sample(labels)} }}"
        yield f"    theorem input_{number}: sample_{number}.input() = ({goal}, {body}) {{ Refl() }}"


PROBE = Probe("conflict_scripts", "identifier", "scope_function_probe", "ScopeProbe", prelude=prelude)
MODULE = replace(PROBE, name="conflict_modules", prefix="identifiermodule")


def observe_modules(engine, prefix, inputs, decode_row):
    if prefix != MODULE.prefix or inputs != cases(True):
        raise ValueError("expected the generated declaration modules")
    return compile_modules(engine, inputs, decode_row)


def predictions(inputs):
    return {Reading(i, c, p): c.proposed(p) for i, c in enumerate(inputs, 1) for p in POLICIES}


def check(inputs, observations, replay, *, policy="amended", detail=False, module=False):
    if inputs != cases(module) or not observations or policy not in POLICIES:
        raise ValueError("expected the scope suite, a policy and at least one engine")
    answers = {name: {c: decode(row) for c, row in zip(inputs, rows, strict=True)}
               for name, rows in observations.items()}
    expected = predictions(inputs)
    differences = [(r, bit(not y)) for r, y in expected.items() if any(a[r.case] != y for a in answers.values())]
    kind = "modules" if module else "function bodies"
    print(f"{len(inputs)} {kind} per engine. Scoring against {policy}.", flush=True)
    prove(MODULE if module else PROBE, [(r, bit(y)) for r, y in expected.items()], differences, replay)
    print(f"Proved {len(differences)} distinct policy differences.")
    failed = False
    for name, rows in answers.items():
        for p in POLICIES:
            misses = [r for r, y in expected.items() if r.policy == p and y != rows[r.case]]
            print(f"{name} ({p}): {len(inputs) - len(misses)}/{len(inputs)} agree.")
            failed |= p == policy and bool(misses)
            for r in misses if detail else misses[:2]:
                result = "compiled" if rows[r.case] else "syntax error"
                print(f"  {r}  observed {result}")
    return failed
