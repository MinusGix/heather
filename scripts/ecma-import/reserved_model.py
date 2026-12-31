"""Lower the restricted-name lists, role guards and syntactic early errors."""
import re

import identifier_grammar as g
import reserved_schema as schema
from parameter_model import indent
from source import DIRECTORY

OUTPUT = DIRECTORY / "identifier_restrictions.hthr"
ROLES = dict(zip(schema.ROLES, ("Reference", "Binding", "Label"), strict=True))


def shared(algorithms):
    choices = {r.restrictions for r in algorithms if r.restrictions is not None}
    if len(choices) != 1:
        raise ValueError("missing or conflicting identifier restrictions")
    return choices.pop()


def guard(alt, word):
    match = re.fullmatch(r"(?:\[~(Yield|Await)\] )?`" + word + "`", alt)
    if not match:
        raise ValueError(f"expected a grammar alternative for {word}")
    return "! c." + match[1].lower() + "_flag" if match[1] else "true"


def definitions(rules, prefix=""):
    out = {}

    def fn(name, args, body, ty="Bool"):
        out[name] = indent(f"fn {prefix}{name}({args}) → {ty} {{\n{indent(body)}\n}}")

    def disjunction(tests):
        # The formatter indents each left child of the disjunction once.
        return tests[0] + "".join("\n" + "    " * (len(tests) - i) + "|| " + test
                                  for i, test in enumerate(tests[1:], 1))

    def test(word):
        if word not in ("yield", "await"):
            raise ValueError(f"unrecognized contextual keyword {word}")
        return "f.is_" + word

    def literal(word):
        return f'"{word}"'

    def flag(name):
        return "c." + name.lower() + "_flag"

    for name, words in (("reserved", rules.reserved), ("strict_words", rules.strict), ("restricted", rules.binding)):
        members = ", ".join(map(literal, words))
        if len(members) > 75:
            members = "\n" + "".join(f"    {literal(w)},\n" for w in words)
        fn(name, "cs: List<ℕ>", "listed(cs, [" + members + "])")
    fn("facts", "cs: List<ℕ>",
       f'⟨same(cs, "yield"), same(cs, "await"), {prefix}reserved(cs), {prefix}strict_words(cs), {prefix}restricted(cs)⟩',
       "Facts")

    for i, token in enumerate(("yield", "await"), 1):
        choices = "\n".join(f"    {tag} => {guard(g.SHAPES[node][i], token)}," for node, tag in ROLES.items())
        fn(token + "_guard", "c: Context, r: Role", "match r {\n" + choices + "\n}")
    fn("syntax", "c: Context, r: Role, plain: Bool, f: Facts", f"""if plain && f.reserved {{
    if f.is_yield && {prefix}yield_guard(c, r) {{
        Some(LiteralYield)
    }} else if f.is_await && {prefix}await_guard(c, r) {{
        Some(LiteralAwait)
    }} else {{
        None
    }}
}} else {{
    Some(Ordinary)
}}""", "Option<Route>")

    # The Identifier alternative is shared by all three roles.
    # BindingIdentifier has two additional rules on *literal* tokens.
    tests = ["c.strict && f.strict",
             "c.module_goal && " + test(rules.module),
             "f.reserved" + "".join(" && ! " + test(word) for word in rules.exceptions)]
    fn("identifier_error", "c: Context, f: Facts", disjunction(tests))
    tests = [prefix + "identifier_error(c, f)", "binds(r) && c.strict && f.restricted"]
    tests.extend(flag(name) + " && " + test(word) for name, word in rules.name_tests)
    fn("name_error", "c: Context, r: Role, f: Facts", disjunction(tests))
    y, a = map(flag, rules.binding_flags)
    fn("early", "c: Context, r: Role, f: Facts, route: Route", f"""match route {{
    Ordinary => {prefix}name_error(c, r, f),
    LiteralYield => c.strict || binds(r) && {y},
    LiteralAwait => c.module_goal || binds(r) && {a},
}}""")
    return out


def functions(rules, prefix=""):
    return "namespace IdentifierUse {\n" + "\n\n".join(definitions(rules, prefix).values()) + "\n}"


def comparison(algorithms):
    from proof_groups import compare_group

    rule = next(r for r in algorithms if r.restrictions is not None)
    return compare_group(rule, functions(shared(algorithms), "candidate_"))
