"""Lower name-conflict conditions on typed productions to Heather."""
import bound_model
from parameter_model import indent
from source import DIRECTORY
import conflict_schema as c

OUTPUT = DIRECTORY / "scope_errors.hthr"


def definition(checks, prefix):
    site = checks.site
    args = []
    if any(test.exception for test in checks.tests):
        args.append("web: Bool")
    if site.name in ("block", "cases"):
        args.append("code: Strict::Code")
    if site.parameter:
        args.append(f"p: Names::{site.parameter}")
    args.append(f"body: Scope::Tree(Scope::Kind::{site.body})")

    lines = []
    if site.parameter:
        lines.append(f"let names := Names::{bound_model.function(site.parameter)}(p);")
    scope = "Scope::fold(body)" + (".ordinary" if site.body == "StatementList" else "")
    lines.append(f"let region := {scope};")

    def names(ref):
        if ref == c.Reference(c.BOUND, site.parameter) and site.parameter:
            return "names"
        if ref == c.Reference(c.scope.LN, site.body):
            return "region.names" if site.body == "Block" else "region.lexical.names"
        if ref == c.Reference(c.scope.VN, site.body):
            return "region.variable().names" if site.body == "Statement" else "region.variable.names"
        raise ValueError(f"unknown reference {ref} for {site.name}")

    def expression(test):
        left = names(test.left)
        if test.right:
            answer = f"overlap({left}, {names(test.right)})"
        elif test.name == c.FORBIDDEN:
            answer = f'Lexical::includes({left}, JSString::ascii("{test.word}"))'
        else:
            answer = f"Early::duplicates({left})"
        if not test.positive:
            answer = "! " + answer
        if test.exception == "identifier":
            answer += " && ! (web && identifier(p))"
        elif test.exception in ("sloppy", "strict"):
            sign = "! " if test.exception == "sloppy" else ""
            answer += f" && ! (web && {sign}Strict::is_strict(code) && only_functions(region.lexical))"
        elif test.exception:
            raise ValueError(f"unknown scope exception {test.exception}")
        return answer

    fields = [expression(test) for test in checks.tests]
    if len(fields) == 1:
        ty = "Bool"
        lines.extend(fields)
    else:
        # The result layout is shared by productions with the same
        # tests. Do not silently permute the Boolean positions.
        ty = {c.PAIR: "Body", (c.DUPLICATE, c.LEXICAL, c.VARIABLE): "Handler",
              (c.FORBIDDEN, c.VARIABLE, c.DUPLICATE): "Iteration"}[tuple(t.name for t in checks.tests)]
        lines.append("⟨\n" + indent(",\n".join(fields)) + ",\n⟩")
    title = f"fn {prefix}{site.name}(" + ", ".join(args) + f") → {ty}"
    if len(indent(title + " {")) > 120:
        title = f"fn {prefix}{site.name}(\n" + indent(",\n".join(args)) + f",\n) → {ty}"
    return indent(title + " {\n" + indent("\n".join(lines)) + "\n}")


def definitions(groups, prefix=""):
    return {group.site.name: definition(group, prefix) for group in groups}


def functions(groups, prefix=""):
    return "namespace ScopeCheck {\n" + "\n\n".join(definitions(groups, prefix).values()) + "\n}"


def comparison(rule):
    from proof_groups import compare_group

    return compare_group(rule, functions(rule.conflicts, "candidate_"))
