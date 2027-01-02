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
import examples::c::two_calls::property;
"""
    return imports + "\n"


@dataclass(frozen=True)
class Caller:
    first: Context
    other: str
    images: tuple[int, ...]

    @property
    def scope(self):
        return PREFIX + "Chain::" + self.first.model.upper()

    def question(self, q, number):
        key = f"Ask{number}"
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
        if q.want:
            claim = f"{q.field}, {q.want}"
            typ = f"Named::Prediction({pair}, saved({a}), {claim})"
            solve = "by c_predict_chain(one, same)"
            pre = ""
            conclusion = f"Named::Answered({model}, first({a}), m, {ret}.run.second.out, {claim})"
            rule, args, prop = "answer", "init", "Value"
        else:
            claim = q.field
            typ = f"Named::Preserved({pair}, {claim})"
            solve = (f"Named::Preserved::mk({path}, same,\n"
                     "            by c_untouched(one), by c_untouched(two))")
            pre = f",\n        x: Reading, prior: Member({src}, m, {claim}, x)"
            conclusion = f"Member({src}, {ret}.run.second.out, {claim}, x)"
            rule, args, prop = "keeps", "prior", "Keeps"
        proof = f"""namespace {scope} {{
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

    theorem answer({one.bind}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable({src}, s, {one.root}),
        init: Named::Initial({src}, m, {fs}){pre}):
        {conclusion}
    {{
        resolved({a}).source({args}, {ret})
    }}
}}"""
        yield proof, scope + "::answer"
        for i in self.images:
            dest = self.scope + f"::Image{i}"
            yield f"""namespace {dest} {{
    theorem {key}({one.bind}):
        built({a}).Ensures(Forward::{prop}({model}, first({a}), {claim}))
    {{
        built({a}).{rule}({key}::resolved({a}))
    }}
}}""", dest + "::" + key


def buffer(line, number, contexts, paired=False):
    q = Question.parse(line)
    parts, roots = [], []
    for ctx in contexts:
        for body, name in ctx.question(q, number):
            parts.append(body)
            roots.append(name)
    require(roots and len(roots) == len(set(roots)), "missing or duplicate claim")
    return "\n\n".join(parts) + "\n", roots
