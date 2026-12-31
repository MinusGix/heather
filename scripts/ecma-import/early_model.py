"""Compile the early error predicates without widening the published grammar."""
import parameter_grammar as p
from source import DIRECTORY

OUTPUT = DIRECTORY / "early_rules.hthr"
PARAMS = {
    p.FORMALS: "group(ps).simple",
    p.UNIQUE: "unique(ps).simple",
    p.SETTER: "setter(ps).simple",
    p.ARROW: "arrow(ps).simple",
    p.COVER: "async_cover(ps)",
}


def signed(test, positive):
    return test if positive else "! " + test


def directive(site, rule):
    op = {"ConciseBody": "arrow", "AsyncConciseBody": "async_arrow"}.get(site.body, "function_body")
    local = signed(f"Strict::{op}(xs)", rule.first)
    simple = signed("Parameters::" + PARAMS[site.parameter], rule.second)
    return f"{local} {rule.join} {simple}"


def clause(pattern, rhs):
    head = "            " + pattern + " =>"
    return head + (" " if len(head) + len(rhs) < 118 else "\n                ") + rhs + ","


def unused(pattern):
    return pattern.replace("xs", "_").replace("ps", "_")


def decisions(rules, prefix=""):
    own = []
    inherited = []
    tests = {site.pattern: {r.test: r for r in entries} for site, entries in rules}
    if "duplicates" not in tests["Unique"]:
        raise ValueError("missing UniqueFormalParameters check")
    complex_list = signed("Parameters::series(ps).simple", tests["Regular"]["complex"].first)
    unique = f"{prefix}unique(names)"
    for site, _ in rules:
        if not site.unique:
            continue
        checks = tests[site.pattern]
        pattern = unused(site.pattern)
        if site.unique == "one":
            # The bare async binding has just one name and is simple.
            own.append(clause(pattern, "false"))
            inherited.append(clause(pattern, "false"))
            continue
        own.append(clause(site.pattern, directive(site, checks["directive"])))
        if site.unique == "strict":
            guard = signed("Strict::is_strict(code(h, outer))", checks["strict"].first)
            inherited.append(clause(pattern, f"{guard} && {unique}"))
        elif site.unique == "setter" and "duplicates" in checks:
            inherited.append(clause(pattern, "duplicates(names)"))
        elif site.unique == "unique":
            inherited.append(clause(pattern, unique))
        elif site.unique == "cover":
            # Only the covered parenthesized production descends into
            # UniqueFormalParameters. The bare form has a single name.
            inherited.append(clause("Arrow(Bare, _)", "false"))
            inherited.append(clause("Arrow(Parenthesized(_), _)", unique))
        else:
            raise ValueError(f"unrecognized uniqueness rule for {site.pattern}")
    local = "\n".join(own)
    guards = "\n".join(inherited)
    return f"""namespace Early {{
    fn {prefix}unique(names: List<JSString>) → Bool {{
        duplicates(names)
    }}

    fn {prefix}published(g: Parameters::Group, names: List<JSString>) → Bool {{
        match g {{
            Regular(ps) => {complex_list} && duplicates(names),
            _ => false,
        }}
    }}

    fn {prefix}directive(h: Head) → Bool {{
        match h {{
{local}
        }}
    }}

    fn {prefix}enforce(h: Head, outer: Strict::Code, names: List<JSString>) → Bool {{
        match h {{
{guards}
        }}
    }}
}}"""


def comparison(rule):
    from proof_groups import compare_group

    return compare_group(rule, decisions(rule.early, "candidate_"))
