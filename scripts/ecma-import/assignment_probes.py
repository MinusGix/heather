"""Propose equations for assignment observations and locate failed proofs."""
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from assignment_tests import shell
from source import DIRECTORY, ROOT, TARGET


SCRIPT = Path(__file__).with_name("assignment-cases.js")
OUT = TARGET / "ecma"
OPS = {"=": "Simple", "&&=": "Logical(AndAlso)", "||=": "Logical(OrElse)", "??=": "Logical(Coalesce)"}
TESTS = ("ChangeKey", "ConstantKey", "SymbolName", "OwnData", "Missing", "Frozen", "Closed", "NoSetter", "NoGetter",
         "ParentData", "ParentAccessor", "ReplaceSetter", "FreezeDuringRight", "ChangeParent", "FailBase", "FailName",
         "FailConversion", "FailGetter", "FailRight", "FailSetter", "NullBase", "NullThrowKey", "NullThrowRight")
SHORT = {"ChangeKey", "ConstantKey", "Frozen", "ParentAccessor", "FailRight", "FailSetter"}


@dataclass(frozen=True)
class Case:
    op: str
    fixture: str
    old: bool | None
    strict: bool

    def input(self):
        return [self.op, self.fixture, self.old, self.strict]

    def term(self):
        return f"observe({OPS[self.op]}, {self.fixture}, {value(self.old)}, {bit(self.strict)})"

    def __str__(self):
        return f"{self.op} {self.fixture} old={json.dumps(self.old)} {'strict' if self.strict else 'sloppy'}"


def cases():
    for op in OPS:
        for fixture in TESTS:
            values = [True if op == "&&=" else None]
            if op != "=" and fixture in SHORT:
                values.append(op == "||=")
            for old in values:
                for strict in (False, True):
                    yield Case(op, fixture, old, strict)


def bit(b):
    if type(b) is not bool:
        raise ValueError("expected a Boolean")
    return "true" if b else "false"


def value(v):
    if type(v) is bool:
        return f"Boolean({bit(v)})"
    if v is None:
        return "Null"
    if type(v) is str:
        names = {"parent": "Object(0)", "child": "Object(1)", "error": "Object(10)", "replacement": "Symbol(1)",
                 "undefined": "Undefined"}
        if v in names:
            return names[v]
    raise ValueError(f"unknown value {v!r}")


def method(id_):
    if id_ is None:
        return "None"
    if type(id_) is not int or id_ not in (2, 3, 4):
        raise ValueError("unexpected function id")
    return f"Some({id_})"


def descriptor(raw):
    if raw is None:
        return "None"
    kind, a, b, enumerable, configurable = raw
    attrs = f"{bit(enumerable)}, {bit(configurable)}"
    if kind == "data":
        return f"Some(DataProperty({value(a)}, {bit(b)}, {attrs}))"
    if kind == "accessor":
        return f"Some(AccessorProperty({method(a)}, {method(b)}, {attrs}))"
    raise ValueError(f"unexpected descriptor {kind}")


def event(e):
    names = {"base": "Base", "index": "Index", "right": "Right", "convert:string": "Convert"}
    if type(e) is str and e in names:
        return names[e]
    if isinstance(e, list) and len(e) == 2 and e[0] == "get":
        return f"Getter({value(e[1])})"
    if isinstance(e, list) and len(e) == 4 and e[0] == "set" and type(e[1]) is int and e[1] in (3, 4):
        return f"Setter({e[1]}, {value(e[2])}, {value(e[3])})"
    raise ValueError(f"unexpected event {e!r}")


def observation(raw):
    (kind, result), events, errors, child, parent, other = raw
    if kind not in ("ok", "throw") or errors not in ([], ["TypeError"], ["ReferenceError"]):
        raise ValueError("unexpected completion or allocation")
    if not isinstance(events, list) or bool(errors) != (result == "error") or (errors and kind != "throw"):
        raise ValueError("inconsistent trace or error")
    tag = "Ok" if kind == "ok" else "Err"
    log = ", ".join(map(event, events))
    cells = ", ".join(map(descriptor, (child, parent, other)))
    return f"Observation::mk({tag}({value(result)}), [{log}], [{', '.join(errors)}], {cells})"


def observe(engine, inputs):
    batch = json.dumps([case.input() for case in inputs])
    source = SCRIPT.read_text(encoding="utf-8") + f"""
const output = typeof print === "function" ? print : console.log;
output(JSON.stringify({batch}.map(assignmentCase)));
"""
    with TemporaryDirectory(dir=TARGET) as tmp:
        file = Path(tmp) / SCRIPT.name
        file.write_text(source, encoding="utf-8")
        results = json.loads(shell(engine, file))
    if not isinstance(results, list) or len(results) != len(inputs):
        raise ValueError(f"{engine}: expected one result per input")
    return list(map(observation, results))


def equations(path, rows):
    lines = ["import assignment_observations;", "", "namespace AssignmentProbe {"]
    positions = {}
    for number, (case, actual) in enumerate(rows, 1):
        lines.append(f"    // {case}")
        lines.append(f"    theorem observation_{number}: {case.term()} =")
        lines.append(f"        {actual}")
        lines.append("    { Refl() }")
        positions[len(lines)] = (case, actual)
    path.write_text("\n".join(lines + ["}", ""]), encoding="utf-8")
    return positions


def check(path, wire=None):
    cmd = ["scripts/capped", TARGET / "release/heather", "check", "--cache", TARGET / "k1-cache",
           "--root", DIRECTORY, path]
    if wire:
        cmd += ["--wire-out", wire]
    return subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def classify(rows, directory=OUT):
    """Each distinct answer is proposed once. Never choose a winner by
    voting. Only a failed Refl at the generated proof is a disagreement."""
    rejected = set()
    # Heather reports up to 100 errors. Retry any residual batch instead
    # of assuming that all the unreported observations were accepted.
    remaining = list(rows)
    file = directory / "assignment-candidates.hthr"
    while remaining:
        positions = equations(file, remaining)
        run = check(file)
        if run.returncode == 0:
            break
        failures = set()
        for line in run.stdout.splitlines():
            if ": error:" not in line:
                continue
            match = re.fullmatch(r"(.+):(\d+):\d+: error: `Refl\(\)` proves an equality only.*", line)
            if not match or (ROOT / match[1]).resolve() != file or int(match[2]) not in positions:
                raise ValueError(run.stdout[:1600])
            failures.add(positions[int(match[2])])
        if not failures:
            raise ValueError(run.stdout[:1600])
        rejected.update(failures)
        remaining = [row for row in remaining if row not in failures]
        file = directory / "assignment-recheck.hthr"
    return rejected
