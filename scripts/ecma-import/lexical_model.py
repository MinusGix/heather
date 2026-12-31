"""Compile the three lexical early errors using the containing declaration."""
import bound_model
from parameter_model import indent
from source import DIRECTORY

OUTPUT = DIRECTORY / "lexical_rules.hthr"


def shared(algorithms):
    tests = [a.lexical for a in algorithms if a.lexical is not None]
    if len(tests) != 1:
        raise ValueError("expected one set of lexical early errors")
    return tests[0]


def definitions(tests, prefix=""):
    out = {}

    def fn(name, args, body, ty="Bool"):
        out[name] = indent(f"fn {prefix}{name}({args}) → {ty} {{\n{indent(body)}\n}}")

    def signed(condition, positive):
        return condition if positive else "! " + condition

    names = "names: List<JSString>"
    fn("forbidden", names, signed(f'includes(names, JSString::ascii("{tests.word}"))', tests.contains))
    fn("duplicate", names, signed("Early::duplicates(names)", tests.duplicates))
    join = " && " if tests.conjunction else " || "
    fn("initializer", "present, constant: Bool",
       signed("present", not tests.absent) + join + signed("constant", tests.constant))

    # Expand the optional child on the selected RHS. An initializer in
    # a binding pattern is never the optional one tested by this rule.
    arms = []
    for alt, tag, fields in bound_model.constructors("LexicalBinding"):
        answer = "false"
        if alt.index == 0:
            present = str("Initializer" in alt.children).lower()
            answer = f"{prefix}initializer({present}, constant)"
        pattern = bound_model.apply(tag, ["_"] * len(fields))
        arms.append(f"{pattern} => {answer},")
    fn("binding", "b: Names::LexicalBinding, constant: Bool", "match b {\n" + indent("\n".join(arms)) + "\n}")
    fn("check", "d: Names::LexicalDeclaration", f"""match d {{
    LexDecl(_, xs) => {{
        let names := Names::bindings(xs);
        let constant := Constant::lex_decl(d);
        ⟨{prefix}forbidden(names), {prefix}duplicate(names), any_binding(xs, λ b => {prefix}binding(b, constant))⟩
    }},
}}""", "Errors")
    return out


def functions(tests, prefix=""):
    return "namespace Lexical {\n" + "\n\n".join(definitions(tests, prefix).values()) + "\n}"


def comparison(algorithms):
    from proof_groups import compare_group

    rule = next(a for a in algorithms if a.lexical is not None)
    return compare_group(rule, functions(shared(algorithms), "candidate_"))
