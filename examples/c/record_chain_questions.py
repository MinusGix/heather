"""Turn a question at the caller's return into one reusable field proof.

Select a field in both interfaces. The kernel checks the shared
declarations, address, type and offset. No answer or field value is
read from the receipt by this code.
"""

from dataclasses import dataclass

from k1 import require
from record_proof import PREFIX, selector, symbol
from record_questions import Context, Question


def header(compiled):
    imports = """import self::first::comparison;
import self::first::contracts;
import self::second::comparison;
import self::chain;
import self::caller;
import examples::c::tactic::predict_chain;
import examples::c::tactic::untouched;
import std::core::option;
"""
    if compiled:
        imports += """import self::driver;
import examples::c::two_calls::combine;
"""
    return imports + "\n"


def conjunction(facts, combine):
    result = facts[-1]
    for fact in reversed(facts[:-1]):
        result = combine(fact, result)
    return result


@dataclass(frozen=True)
class Clause:
    resolution: str
    result: str
    source: str
    post: str
    proof: str


@dataclass(frozen=True)
class Caller:
    first: Context
    other: str
    images: tuple[int, ...]

    @property
    def abi(self):
        return "Object::Target::" + ("sysv" if self.first.model == "lp64" else "windows")

    @property
    def scope(self):
        return PREFIX + "Chain::" + self.first.model.upper()

    def clause(self, q, key):
        scope = self.scope + "::" + key
        one = self.first
        a = one.args
        f, g = "First::" + one.model.upper(), "Second::" + one.model.upper()
        model = f + "::model"
        file = "First::Old::Expanded::file"
        fs = f"{f}::Inferred::fields({a})"
        left, right = (x + "::old.signature_of(" + x + "::declared)" for x in (f, g))
        pair = f"{model}, first({a}), second({a}, argument(a))"
        path = selector((self.other, *q.path[1:]))
        src = f"{model}, {file}, a"
        ret = f"run({a}, s, m, live, init).result"
        # Resolve against interfaces under abstract files. Otherwise a
        # failed instance search can evaluate both complete parsers.
        other = symbol(self.other)
        general = (f"m, Named::Invocation::mk(src, a, {one.root}, {fs}),\n"
                   f"            Named::Invocation::mk(dst, argument(a), {other}, second({a}, argument(a)).fields)")
        known = f"{key}::resolved({a})"
        if q.want:
            claim = f"{q.field}, {q.want}"
            typ = f"Named::Prediction({pair}, saved({a}), {claim})"
            solve = "by c_predict_chain(one, same)"
            result = f"Named::Answered({model}, first({a}), m, {ret}.run.second.out, {claim})"
            source = f"{known}.source(init, {ret})"
            post = f"Forward::Value({model}, first({a}), {claim})"
            proof = f"Forward::value({self.abi}, {known})"
        else:
            typ = f"Named::Preserved({pair}, {q.field})"
            solve = (f"Named::Preserved::mk({path}, same,\n"
                     "            by c_untouched(one), by c_untouched(two))")
            result = (f"(x: Reading) → Member({src}, m, {q.field}, x)\n"
                      f"            → Member({src}, {ret}.run.second.out, {q.field}, x)")
            source = f"λ _ prior => {known}.source(prior, {ret})"
            post = f"Forward::Keeps({model}, first({a}), {q.field})"
            proof = f"Forward::keep({self.abi}, saved({a}), {known})"
        resolution = f"""namespace {scope} {{
    theorem solve({one.bind}, m: DataModel, src, dst: Text,
        one: interface_of(m, src) = Some({f}::interface),
        two: interface_of(m, dst) = Some({g}::interface),
        share_both: Named::Shared(m, src, a, {one.root}, dst, argument(a), {other})):
        {typ.replace(pair, general)}
    {{
        have same: Named::Alias({general}, {q.field}, {path}) := by c_alias(share_both, one, two);
        {solve}
    }}

    theorem resolved({one.bind}):
        {typ}
    {{
        solve({a}, {model}, {file}, Second::Old::Expanded::file,
            {left}, {right}, share({a}, argument(a), Refl()))
    }}
}}"""
        return Clause(resolution, result, source, post, proof)

    def question(self, terms, number):
        key = f"Ask{number}"
        one, a = self.first, self.first.args
        prefix = "First::" + one.model.upper()
        src = f"{prefix}::model, First::Old::Expanded::file, a"
        scope = self.scope + "::" + key
        parts = [self.clause(q, f"{key}_{i}") for i, q in enumerate(terms)]
        # The source terms all refer to the very same run(...).result.
        result = " ∧\n        ".join(f"({p.result})" for p in parts)
        source = conjunction([p.source for p in parts], lambda a, b: f"⟨{a}, {b}⟩")
        answers = "\n\n".join(p.resolution for p in parts)
        answers += f"""

namespace {scope} {{
    theorem answer({one.bind}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable({src}, s, {one.root}),
        init: Named::Initial({src}, m, {prefix}::Inferred::fields({a}))):
        {result}
    {{
        {source}
    }}
"""
        if self.images:
            post = conjunction([p.post for p in parts], lambda a, b: f"Forward::Both({a}, {b})")
            proof = conjunction([p.proof for p in parts], lambda a, b: f"{a}.both({b})")
            answers += f"""
    fn post({one.bind}) → Forward::Property {{ {post} }}

    theorem facts({one.bind}):
        Forward::Provides({self.abi}, first({a}), second({a}, argument(a)), saved({a}), post({a}))
    {{
        {proof}
    }}
"""
        yield answers + "}", scope + "::answer"
        for i in self.images:
            dest = self.scope + f"::Image{i}"
            yield f"""namespace {dest} {{
    theorem {key}({one.bind}): built({a}).Ensures({key}::post({a})) {{
        built({a}).provides({key}::facts({a}))
    }}
}}""", dest + "::" + key


def buffer(line, number, contexts, paired=False):
    terms = [Question.parse(text.strip()) for text in line.split("&&")]
    parts, roots = [], []
    for ctx in contexts:
        for body, name in ctx.question(terms, number):
            parts.append(body)
            roots.append(name)
    require(roots and len(roots) == len(set(roots)), "missing or duplicate claim")
    return "\n\n".join(parts) + "\n", roots
