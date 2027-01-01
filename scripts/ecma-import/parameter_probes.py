"""Compare the published and proposed parameter checks on the same scripts.

JavaScript text and the Heather inputs share a grammar derivation.
Predictions only propose equations. Both the equations and every
distinct disagreement must be checked before reporting scores.
"""
from dataclasses import dataclass
import json

import source_terms as terms
import syntax_forms
from parameter_cases import LEAVES, Identifier, Tree, elements, examples, formals, item
from probe_results import Probe, bit, prove


FLAVORS = {"Ordinary": "", "Generator": "*", "Asynchronous": "async ", "AsyncGenerator": "async *"}
BODIES = {
    "empty": (),
    "directive": ('"use strict"',),
    "escaped": (r'"\x75se strict"',),
    "late": ("0", '"use strict"'),
}
EDITIONS = ("Published", "Proposed")
VARIANTS = tuple(examples())


def statements(body):
    return "".join(token + ";" for token in BODIES[body])


def projection(body):
    parts = ["OtherStatement" if token == "0" else f"Strict::literal({json.dumps(token)})"
             for token in BODIES[body]]
    return "[" + ", ".join(parts) + "]"


@dataclass(frozen=True)
class Context:
    kind: str
    flavor: str = "Ordinary"
    strict: bool = False
    body: str = "empty"

    def outer(self):
        if self.kind in ("class", "class-setter"):
            return "ClassCode"
        items = projection("directive" if self.strict else "empty")
        return f"FunctionCode({items}, GlobalCode([]))"

    @property
    def key(self):
        return "_".join((self.kind.replace("-", "_"), self.flavor, bit(self.strict), self.body))

    def argument_type(self):
        if self.kind.endswith("setter"):
            return "Names::FormalParameter"
        if self.kind.endswith("bare"):
            return "Names::BindingIdentifier"
        return "Names::FormalParameters"

    def argument(self, ps):
        if self.kind.endswith("setter"):
            if ps.tag != "Formals" or ps.children[0].tag != "OneFormal":
                raise ValueError("expected one setter parameter")
            return ps.children[0].children[0].term(Identifier.label)
        if self.kind.endswith("bare"):
            if ps != formals(item("a")):
                raise ValueError("expected one bare binding")
            element, = elements(ps)
            return element.children[0].children[0].term(Identifier.label)
        return name(ps)

    def normal(self, arg):
        if self.kind.endswith("setter"):
            return f"Formals(OneFormal({arg}))"
        if self.kind.endswith("bare"):
            return f"Formals(OneFormal(Parsed::named({arg})))"
        return arg

    def policy(self):
        bare = self.kind.endswith("bare")
        local = self.body == "directive"
        ordinary = self.kind in ("declaration", "expression")
        unique = (local or self.strict) if ordinary else not bare
        nested = not (bare or self.kind.endswith("setter"))
        return f"Context::mk({bit(local)}, {bit(unique)}, {bit(nested)})"

    def head(self, arg):
        kind, flavor = self.kind, "Early::Flavor::" + self.flavor
        body = projection(self.body)
        if kind in ("declaration", "expression"):
            return f"FnHead({flavor}, {arg}, {body})"
        if kind in ("object", "class"):
            return f"MethodHead({flavor}, Unique({arg}), {body})"
        if kind in ("setter", "class-setter"):
            return f"SetterHead(SetParameter({arg}), {body})"
        concise = "ExpressionBody" if self.body == "empty" else f"BlockBody({body})"
        if kind in ("bare", "async-bare"):
            return (f"ArrowHead(ShortArrow({arg}), {concise})" if kind == "bare"
                    else f"BareAsyncHead(AsyncId({arg}), {concise})")
        group = f"Parens(Unique({arg}))"
        if kind == "arrow":
            return f"ArrowHead(ArrowGroup({group}), {concise})"
        if kind == "async-arrow":
            return f"CallHead(RefinedCall(AsyncHead({group})), {concise})"
        raise ValueError(f"unknown function form {kind}")

    def script(self, ps):
        kind = self.kind
        outer = statements("directive" if self.strict else "empty")
        flags = FLAVORS[self.flavor]
        body = statements(self.body)
        params = ps.source()
        suffix = f"({params}) {{ {body} }}"
        if kind in ("declaration", "expression"):
            keyword = ("async " if "async" in flags else "") + ("function*" if "*" in flags else "function")
            fn = f"{keyword} f{suffix}"
            code = f"{fn} return f;" if kind == "declaration" else f"return ({fn});"
        elif kind in ("object", "class", "setter", "class-setter"):
            setter = kind.endswith("setter")
            method = ("set " if setter else flags) + "f" + suffix
            obj = f"(class {{ {method} }}).prototype" if kind.startswith("class") else f"({{ {method} }})"
            expr = f'Object.getOwnPropertyDescriptor({obj}, "f").set' if setter else f"{obj}.f"
            code = f"return {expr};"
        elif kind in ("arrow", "async-arrow", "bare", "async-bare"):
            prefix = "async " if kind.startswith("async") else ""
            args = params if kind.endswith("bare") else f"({params})"
            expr = "0" if self.body == "empty" else f"{{ {body} }}"
            code = f"return ({prefix}{args} => {expr});"
        else:
            raise ValueError(f"unknown function form {kind}")
        # An outer function keeps declarations local even in sloppy scripts.
        return f"(function () {{ {outer} {code} }})()"


@dataclass(frozen=True)
class Case:
    context: Context
    params: Tree

    def input(self):
        return self.context.script(self.params)

    def __str__(self):
        return self.input()


def cases():
    rows = []
    for ps in VARIANTS:
        for kind in ("declaration", "expression", "object", "class"):
            for flavor in FLAVORS:
                rows.append(Case(Context(kind, flavor), ps))
        for kind in ("arrow", "async-arrow"):
            rows.append(Case(Context(kind), ps))
        if ps.tag == "Formals" and ps.children[0].tag == "OneFormal":
            for kind in ("setter", "class-setter"):
                rows.append(Case(Context(kind), ps))
        for strict, body in ((True, "empty"), (False, "directive"), (False, "escaped"), (False, "late")):
            rows.append(Case(Context("expression", strict=strict, body=body), ps))
    # Cover inherited and local strictness in every family without
    # multiplying the deep pattern cases by every directive spelling.
    a, b = item("a"), item("b")
    simple = formals(a)
    for ps in (simple, formals(a, a), formals(item("a", True)), formals(a, end="a"), formals(a, end="b")):
        for strict, body in ((True, "empty"), (False, "directive"), (True, "directive")):
            for kind in ("declaration", "object", "class"):
                if strict and kind == "class":
                    continue
                for flavor in FLAVORS:
                    rows.append(Case(Context(kind, flavor, strict, body), ps))
            for kind in ("arrow", "async-arrow"):
                rows.append(Case(Context(kind, strict=strict, body=body), ps))
            if ps in (simple, formals(item("a", True))):
                rows.append(Case(Context("setter", strict=strict, body=body), ps))
                if not strict:
                    rows.append(Case(Context("class-setter", body=body), ps))
    for kind in ("bare", "async-bare"):
        for strict in (False, True):
            for body in BODIES:
                rows.append(Case(Context(kind, strict=strict, body=body), simple))
    return rows


def profile(ps):
    args = list(elements(ps))
    names = list(ps.names())
    dup = len(names) != len(set(names))
    plain = all(p.tag == "NameElement" and p.children[0].tag == "PlainBinding" for p in args)
    simple = plain and ps.tag not in ("JustRest", "FormalsRest")
    count = 0
    for p in args:
        if p.tag == "DefaultElement" or (p.tag == "NameElement" and p.children[0].tag == "DefaultBinding"):
            break
        count += 1
    return simple, count, dup


def proposal(case, edition):
    ps, ctx = case.params, case.context
    simple, count, dup = profile(ps)
    local = ctx.body == "directive"
    unique = local or ctx.strict or ctx.kind not in ("declaration", "expression")
    check = edition == "Proposed" or ps.tag == "Formals"
    if (local and not simple) or (dup and (unique or (check and not simple))):
        return ["syntax"]
    return ["length", count, False, False, True]


def decode(row):
    if row == ["syntax"]:
        return "InvalidSyntax"
    if (isinstance(row, list) and len(row) == 5 and row[0] == "length"
            and type(row[1]) is int and 0 <= row[1] < 2**53):
        return f"Length({row[1]}, {bit(row[2])}, {bit(row[3])}, {bit(row[4])})"
    raise ValueError(f"invalid length observation {row!r}")


def name(ps):
    return "list_" + str(VARIANTS.index(ps))


@dataclass(frozen=True)
class Reading:
    case: Case
    edition: str

    def term(self):
        c = self.case.context
        return f"observe({self.edition}, head_{c.key}({c.argument(self.case.params)}), outer_{c.key})"

    def __str__(self):
        return f"{self.edition} {self.case}"


def phrase(tree):
    """Supply the discarded leaves as tokens for the generated printer."""
    if isinstance(tree, Identifier):
        return tree
    form = syntax_forms.index()[tree.tag]
    fields = iter(tree.children)
    args = [phrase(next(fields)) if i in form.keep else terms.Fragment(node, tuple(LEAVES[node].split()))
            for i, node in enumerate(form.children)]
    return terms.make(tree.tag, *args)


def contains(tree):
    return isinstance(tree, Tree) and (tree.tag in ("DefaultBinding", "DefaultElement", "DynamicName")
                                       or any(contains(c) for c in tree.children))


def prelude(readings):
    params = {r.case.params: phrase(r.case.params) for r in readings}
    definitions, labels = terms.definitions(params.values())
    yield from definitions
    for word in dict.fromkeys(w for ps in params for w in ps.bindings()):
        yield f"    fn {word.label()} → Names::BindingIdentifier {{ {word.term()} }}"
    for ps in params:
        simple, count, dup = profile(ps)
        omitted = ps.tag in ("JustRest", "CommaFormals", "FormalsRest")
        summary = f"Info::mk(Parameters::Profile::mk({bit(simple)}, {count}), {bit(omitted)}, {bit(dup)})"
        label = name(ps)
        yield f"    fn {label} → Names::FormalParameters {{ {ps.term(Identifier.label)} }}"
        source = json.dumps(ps.source())
        node = labels[params[ps]]
        yield f"    theorem syntax_{label}: {node}.source() = {source} ∧ {node}.tree = {label}"
        yield f"        ∧ Expressions::formals({label}) = {bit(contains(ps))} {{ ⟨Refl(), Refl(), Refl()⟩ }}"
        yield f"    theorem facts_{label}: info({label}) = {summary} {{ Refl() }}"
    for c in dict.fromkeys(r.case.context for r in readings):
        param = "p: " + c.argument_type()
        key = c.key
        yield f"    fn outer_{key} → Strict::Code {{ {c.outer()} }}"
        yield f"    fn head_{key}({param}) → Parsed::Head {{ {c.head('p')} }}"
        yield f"    theorem reduce_{key}(e: Edition, {param}):"
        yield f"        observe(e, head_{key}(p), outer_{key}) = report(e, {c.policy()}, info({c.normal('p')}))"
        yield "    { rw(factor); Refl() }"


def certificate(reading):
    case = reading.case
    return [f"    {{ rw(reduce_{case.context.key}, facts_{name(case.params)}); Refl() }}"]


PROBE = Probe("parameter_lengths", "parameter", "parameter_report", "ParameterProbe",
              certificate=certificate, prelude=prelude)


def check(inputs, observations, replay, *, detail=False, editions=EDITIONS):
    if inputs != cases() or not observations or not editions or not set(editions) <= set(EDITIONS):
        raise ValueError("expected the parameter suite and at least one engine and edition")
    if len({case.input() for case in inputs}) != len(inputs):
        raise ValueError("duplicate source")
    answers = {name: {c: decode(row) for c, row in zip(inputs, results, strict=True)}
               for name, results in observations.items()}
    changed = sum(proposal(c, "Published") != proposal(c, "Proposed") for c in inputs)
    print(f"{len(inputs)} parameter scripts per engine. {changed} distinguish the two rules.", flush=True)
    expected = {Reading(c, e): decode(proposal(c, e)) for e in editions for c in inputs}
    disagreements = {(r, samples[r.case]): None for r, target in expected.items()
                     for samples in answers.values() if samples[r.case] != target}
    prove(PROBE, list(expected.items()), list(disagreements), replay)
    print(f"Proved {len(disagreements)} distinct differences across the selected editions.")
    for edition in editions:
        for engine, samples in answers.items():
            rows = [(r.case, target, samples[r.case]) for r, target in expected.items()
                    if r.edition == edition and samples[r.case] != target]
            syntax = sum("InvalidSyntax" in (target, actual) for _, target, actual in rows)
            print(f"{engine} {edition}: {len(inputs) - len(rows)}/{len(inputs)} observations agree. "
                  f"{syntax} syntax and {len(rows) - syntax} length disagreements.")
            for case, target, actual in rows if detail else rows[:1]:
                print(f"  {case}\n  model {target}, engine {actual}")
    return len(disagreements)
