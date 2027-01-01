"""A pair of star paths reaching equal numbers or module namespace objects."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from probe_results import Probe, bit
from shell_tests import shell
from source import TARGET


ITEMS = {"*": "All", "x": "X", "y": "Y"}
ANSWERS = {"absent": "Some(None)", "number": "Some(Some(false))", "namespace": "Some(Some(true))"}


@dataclass(frozen=True)
class Form:
    item: str
    via: bool

    def term(self):
        return f"Form::mk({ITEMS[self.item]}, {bit(self.via)})"

    def source(self, leaf, name):
        request = f'from "./{leaf}.mjs"'
        if self.via:
            specifier = "* as n" if self.item == "*" else f"{{ {self.item} as n }}"
            return f"import {specifier} {request}\nexport {{ n as {name} }}"
        specifier = f"* as {name}" if self.item == "*" else f"{{ {self.item} as {name} }}"
        return f"export {specifier} {request}"


@dataclass(frozen=True)
class Case:
    left: Form
    right: Form
    shared: bool
    default: bool
    old: bool

    def term(self):
        return (f"observe({bit(self.old)}, {self.left.term()}, {self.right.term()}, "
                f"{bit(self.shared)}, {bit(self.default)})")

    def input(self):
        name = "default" if self.default else "z"
        leaf = "export const x = 42, y = 42"
        return [name, [
            ["p", leaf], ["q", leaf],
            ["a", self.left.source("p", name)],
            ["b", self.right.source("p" if self.shared else "q", name)],
            ["root", 'export * from "./a.mjs"\nexport * from "./b.mjs"'],
        ]]

    def install(self, child):
        name, graph = self.input()
        for label, body in graph:
            (child / f"{label}.mjs").write_text(body + "\n", encoding="utf-8")
        return [name, {k: f"./{child.name}/{k}.mjs" for k in ("root", "p")}]


def cases(old=False):
    forms = [Form(item, via) for item, via in product(ITEMS, (False, True))]
    return [Case(*row, old) for row in product(forms, forms, (False, True), (False, True))]


def decode(answer):
    if not isinstance(answer, str) or answer not in ANSWERS:
        raise ValueError(f"unexpected module namespace observation {answer!r}")
    return ANSWERS[answer]


def predict(case):
    # This is only a proposal. Heather runs the resolver for every case.
    if case.default or not case.shared or case.left.item != case.right.item:
        return ANSWERS["absent"]
    if case.left.item != "*":
        return ANSWERS["number"]
    if case.old and (case.left.via or case.right.via):
        return ANSWERS["absent"]
    return ANSWERS["namespace"]


def observe(engine, prefix, inputs, decoder):
    fixture = Path(__file__).with_name(f"{prefix}-cases.js").read_text(encoding="utf-8")
    with TemporaryDirectory(dir=TARGET) as tmp:
        directory = Path(tmp)
        urls = []
        for index, case in enumerate(inputs):
            child = directory / str(index)
            child.mkdir()
            urls.append(case.install(child))
        script = directory / "driver.js"
        script.write_text(fixture + f"""
const output = typeof print === "function" ? print : console.log;
(async () => {{
  const results = [];
  for (const entry of {json.dumps(urls)}) results.push(await {prefix}Case(entry));
  output(JSON.stringify(results));
}})().catch(error => output(String(error)));
""", encoding="utf-8")
        raw = shell(engine, script)
        try:
            rows = json.loads(raw)
        except ValueError as error:
            raise ValueError(f"{engine}: unexpected module run {raw[:300]!r}") from error
        if not isinstance(rows, list) or len(rows) != len(inputs):
            raise ValueError(f"{engine}: expected one answer for every module graph")
        return list(map(decoder, rows))


def probe(old):
    edition = "2025" if old else "2026"
    return Probe(f"module-exports-{edition}", f"modules-{edition}", "module_probe", "Module::Trial")
