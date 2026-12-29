"""Translate a fixed vocabulary of web observations to Heather values."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import subprocess

from assignment_probes import OPS
from probe_results import Probe, bit
from shell_tests import ANNEX, WEB_TYPEOF, inputs, modes, test_source
from source import ROOT

WEB = Probe("web", "web", "web_observations", "WebProbe")
SCRIPT = Path(__file__).with_name("web-cases.mjs")
SCENES = ("Bare", "Image", "AddImage", "RemoveImage", "Box")


def value(tag):
    tags = {"collection": "Object(3)", "image": "Object(4)", "true": "Boolean(true)",
            "undefined": "Undefined", "null": "Null", "TypeError": "Object(10)"}
    if type(tag) is not str or tag not in tags:
        raise ValueError(f"unexpected value {tag!r}")
    return tags[tag]


def normal(tag):
    if tag == "TypeError":
        raise ValueError("unexpected throw")
    return f"Ok({value(tag)})"


def type_name(name):
    if type(name) is not str or name not in ("undefined", "object", "function", "boolean"):
        raise ValueError("unexpected typeof result")
    return f"Ok(TypeName::{name})"


def accessor(flags):
    if not isinstance(flags, list) or len(flags) != 4:
        raise ValueError("expected accessor descriptor")
    return f"Some(({', '.join(map(bit, flags))}))"


def named(flags):
    if not isinstance(flags, list) or len(flags) != 4:
        raise ValueError("expected named property descriptor")
    v, writable, en, conf = flags
    return f"Some(DataProperty({value(v)}, {bit(writable)}, {bit(en)}, {bit(conf)}))"


def ok_bool(v):
    return f"Ok({bit(v)})"


FACTS = {
    "type": ("kind(Bare)", type_name),
    "callable": ("all.is_callable(web.has_call)", bit),
    "truth": ("web.host().to_boolean(all)", bit),
    "strict": ("all.is_strictly_equal(Undefined)", bit),
    "nullish": ("all.nullish()", bit),
    "repeated": ("get_all.as_operand().strict_eq(get_all.as_operand()).run(initial(Bare)).fst",
                 lambda v: f"Ok(Boolean({bit(v)}))"),
    "own": ("own(Bare).is_some()", bit),
    "descriptor": ("attribute", accessor),
    "bareDirect": ("getter(2, Object(1), []).run(initial(Bare)).fst", normal),
    "set": ("set_all(Boolean(true)).run(initial(Bare)).fst", ok_bool),
    "afterSet": ("after_set(Bare, false)", normal),
    "namedType": ("kind(Image)", type_name),
    "namedOwn": ("own(Image).is_some()", bit),
    "namedDescriptor": ("own(Image)", named),
    "namedGet": ("get_all.run(initial(Image)).fst", normal),
    "direct": ("getter(2, Object(1), []).run(initial(Image)).fst", normal),
    "namedSet": ("set_all(Boolean(true)).run(initial(Image)).fst", ok_bool),
    "afterNamedSet": ("after_set(Image, false)", normal),
    "revealed": ("after_set(Image, true)", normal),
}


@dataclass(frozen=True)
class Fact:
    name: str

    def term(self):
        return FACTS[self.name][0]

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class Assignment:
    op: str
    scene: str
    strict: bool
    throws: bool

    def input(self):
        return [self.op, self.scene, self.strict, self.throws]

    def term(self):
        return f"observe({OPS[self.op]}, {self.scene}, {bit(self.strict)}, {bit(self.throws)})"

    def __str__(self):
        return f"{self.scene} {self.op} {'strict' if self.strict else 'sloppy'} {'throw' if self.throws else 'return'}"


def assignments():
    return [Assignment(*fields) for fields in product(OPS, SCENES, (False, True), (False, True))]


def observation(raw):
    (kind, tag), calls, after, revealed = raw
    if type(calls) is not int or not 0 <= calls < 2 ** 53:
        raise ValueError("unexpected RHS count")
    if kind == "ok":
        result = normal(tag)
    elif kind == "throw" and tag in ("null", "TypeError"):
        result = f"Err({value(tag)})"
    else:
        raise ValueError("unexpected completion")
    return f"Observation::mk({result}, {calls}, {normal(after)}, {normal(revealed)})"


def annex_b(root):
    scripts = {}
    for folder in (ANNEX, WEB_TYPEOF):
        helpers, tests = inputs(root, folder)
        harness = helpers["sta.js"] + helpers["assert.js"] + "var $262 = {IsHTMLDDA: document.all};\n"
        for name, source in tests.items():
            if "includes:" in source:
                raise ValueError(f"unhandled Test262 includes in {name}")
            for strict in modes(source):
                label = f"{folder}/{name} ({'strict' if strict else 'sloppy'})"
                scripts[label] = test_source(source, strict, harness=harness)
    return scripts


def observe(engine, path, cases, scripts):
    batch = {"assignments": [item.input() for item in cases], "tests": list(scripts.values())}
    result = subprocess.run(["node", SCRIPT, engine, path.resolve()], input=json.dumps(batch), cwd=ROOT,
                            check=True, text=True, stdout=subprocess.PIPE, timeout=120)
    data = json.loads(result.stdout)
    version = data["version"]
    if (data["facts"].keys() != FACTS.keys() or len(data["observations"]) != len(cases)
            or len(data["answers"]) != len(scripts)):
        raise ValueError("incomplete web observations")
    rejected = [(key, answer) for key, answer in zip(scripts, data["answers"], strict=True) if answer != "ok"]
    if scripts:
        print(f"{version} Test262 Annex B: {len(scripts) - len(rejected)}/{len(scripts)} runs passed")
        for key, answer in rejected:
            print(f"  FAIL {key}: {answer}")
    facts = [convert(data["facts"][name]) for name, (_, convert) in FACTS.items()]
    return version, facts + list(map(observation, data["observations"])), len(rejected)
