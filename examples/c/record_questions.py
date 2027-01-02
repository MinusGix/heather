"""Translate a field question into a self-contained Heather proof buffer.

Only the binders and module names come from the import receipt. A
prediction gets its meaning and value from Heather's checked interface,
entry heap and result. No Python comparison against the inferred answer.
"""

from dataclasses import dataclass
import re

from k1 import require
from record_infer import keep_paths, versions
from record_proof import MODELS, PREFIX, selector, symbol


def amount(raw):
    require(len(raw) <= 20 and int(raw) < 2**64, "expected a decimal number below 2^64")
    return int(raw)


@dataclass(frozen=True)
class Question:
    path: tuple[str, ...]
    want: str | None

    @property
    def field(self):
        return selector(self.path)

    @classmethod
    def parse(cls, line):
        keep = re.fullmatch(r"keep\s+(\S+)", line)
        if keep:
            return cls(keep_paths([keep[1]])[0], None)
        left, sep, right = line.partition("==")
        require(sep, "use FIELD == INPUT, NUMBER, INPUT +/- NUMBER, old +/- NUMBER, or keep FIELD")
        q = keep_paths([left.strip()])[0]
        rhs = right.strip()
        delta = re.fullmatch(r"(\w+)\s*([+-])\s*([0-9]+)", rhs)
        if delta:
            name, sign, n = delta.groups()
            args = f"{str(sign == '+').lower()}, {amount(n)}"
            want = f"delta({args})" if name == "old" else f"offset({symbol(name)}, {args})"
        elif re.fullmatch(r"[0-9]+", rhs):
            want = f"constant({amount(rhs)})"
        else:
            want = f"input({symbol(rhs)})"
        return cls(q, f"Named::Expect::{want}")

    def resolution(self):
        if self.want is None:
            return "Untouched", "untouched"
        return "Predicts", "predict"


def header(compiled):
    imports = """import self::comparison;
import self::contracts;
import examples::c::tactic::predict;
import examples::c::tactic::untouched;
import std::core::option;
"""
    if compiled:
        imports += """import self::objects;
import self::inferred;
import examples::c::tactic::predict_return;
import examples::c::tactic::keep_dispatch;
import x86::Thread::View::{ View };
"""
    return imports + "\n"


@dataclass(frozen=True)
class Context:
    model: str
    root: str
    bind: str
    args: str
    objects: tuple[str, ...]

    @classmethod
    def load(cls, key, contract, objects):
        require(key in MODELS, "unknown model")
        names, types = ["a"], ["a: Args"]
        for i, item in enumerate(contract["fields"]):
            initial = item["initial"]
            if initial is not None:
                require(initial == f"prior{i}" and item["bytes"] in (4, 8), "unexpected counter")
                names.append(initial)
                types.append(f"{initial}: BitVec({8 * item['bytes']})")
        return cls(key, symbol(contract["root"]), ", ".join(types), ", ".join(names), tuple(objects))

    @property
    def scope(self):
        return PREFIX + self.model.upper()

    def question(self, q, version, cert, number):
        shared = f"Ask{number}"
        key = f"{shared}_{version}"
        src = f"{version.title()}::Expanded::file"
        fields = f"Inferred::fields({self.args})"
        valued = q.want is not None
        scope = self.scope + "::" + key
        fact, rule = q.resolution()
        claim = f"{q.field}, {q.want}" if valued else q.field
        target = fields if valued else f"{self.root}, {fields}"
        # Keep the proof independent of the file while searching. In
        # particular a failed lookup cannot unfold the source parser.
        body = ""
        if version == "old":
            body = f"""namespace {self.scope}::{shared} {{
    theorem resolve({self.bind}, m: DataModel, src: Text, sig: interface_of(m, src) = Some(interface)):
        Named::{fact}(m, src, a, {target}, {claim})
    {{
        by c_{rule}(sig)
    }}
}}

"""
        body += f"""namespace {scope} {{
    theorem resolved({self.bind}):
        Named::{fact}(model, {src}, a, {target}, {claim})
    {{
        {shared}::resolve({self.args}, model, {src}, {version}.signature_of(declared))
    }}
"""
        if valued:
            body += f"""
    theorem answer({self.bind}):
        Named::Ensures(model, {src}, a, {self.root}, {fields}, {claim})
    {{
        resolved({self.args}).source(Inferred::{cert}({self.args}))
    }}
}}"""
        else:
            result = f"Inferred::{version}_result({self.args}, s, m, live, init)"
            body += f"""
    theorem answer({self.bind}, s: Store::Space, m: Store::Pointers::Heap, x: Reading,
        live: Named::Writable(model, {src}, a, s, {self.root}),
        init: Named::Initial(model, {src}, a, m, {fields}),
        prior: Member(model, {src}, a, m, {q.field}, x)):
        Member(model, {src}, a, {result}.out, {q.field}, x)
    {{
        resolved({self.args}).source(prior, {result})
    }}
}}"""
        yield body, scope + "::answer"
        abi = "sysv" if self.model == "lp64" else "windows"
        for obj in self.objects:
            dest = self.scope + "::" + obj
            prediction = f"{key}::resolved({self.args})"
            call = f"InferredCall::{version}_call({self.args}, v)"
            proof = f"{prediction}.run({call})" if valued else f"Named::keeps({prediction}, {call})"
            yield f"""namespace {dest} {{
    theorem {key}({self.bind}, v: View):
        Named::{'Answers' if valued else 'Keeps'}(Object::Target::{abi}, {src},
            InferredCall::selected, {version}_file.machine.code.lines, a, {self.root}, {fields}, v,
            observed.events(v), {claim})
    {{
        {proof}
    }}
}}""", dest + "::" + key


def buffer(line, number, contexts, paired):
    q = Question.parse(line)
    parts, roots = [], []
    for ctx in contexts:
        for version, cert in versions(paired):
            for body, name in ctx.question(q, version, cert, number):
                parts.append(body)
                roots.append(name)
    require(roots and len(roots) == len(set(roots)), "missing or duplicate claim")
    return "\n\n".join(parts) + "\n", roots
