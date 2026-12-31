"""Compile the strictness prose and the operations that consume it."""
import re

import strict_schema as s
from source import DIRECTORY

MODE = DIRECTORY / "strict_code.hthr"
RULES = DIRECTORY / "directive_rules.hthr"
OUTPUT = DIRECTORY / "directives.hthr"


def selected(rule):
    return rule.clause == s.IS_STRICT or rule.clause in s.METHOD


def mode(info, prefix=""):
    """Check the full tokens before any escape or Unicode processing."""
    if info is None:
        raise ValueError("IsStrict requires the strict mode code and prologue definitions")
    return f"""namespace Strict {{
    fn {prefix}directive(token: List<JSCodePoint>) → Bool {{
        let value := codes(token);
        value == {list(map(ord, info.double))}
            || value == {list(map(ord, info.single))}
    }}

    fn {prefix}contains(body: List<Item>) → Bool {{
        match body {{
            [] => false,
            [OtherStatement, .._] => false,
            [LiteralStatement(raw), .._] with (rest) => {prefix}directive(raw) || rest,
        }}
    }}

    fn {prefix}specified(body: Option<List<Item>>) → Bool {{
        match body {{
            None => false,
            Some(items) => {prefix}contains(items),
        }}
    }}

    fn {prefix}mode(code: Code) → Bool {{
        match code {{
            GlobalCode(body) => {prefix}contains(body),
            ModuleCode => true,
            ClassCode => true,
            EvalCode(body, direct, _) with (caller) => {prefix}contains(body) {info.eval_join} (direct && caller),
            FunctionCode(body, _) with (outer) => outer {info.function_join} {prefix}contains(body),
            DynamicCode(body) => {prefix}specified(body),
        }}
    }}
}}"""


def comparison(rule):
    from proof_groups import compare_group

    return compare_group(rule, mode(rule.strictness, "candidate_"))


def truth(value):
    s.expect(value in ("*true*", "*false*"), "expected Boolean literal")
    return value[1:-1]


def cases(rule, test):
    # ES2025 has the same two branches on one line.
    body = " ".join(rule.steps)
    prefix = "1. If " + test + ", return "
    sep = "; else return " if rule.clause == s.IS_STRICT else "; otherwise, return "
    pattern = re.escape(prefix) + r"(\*\w+\*)" + "(?:\\. 1\\. Return |" + re.escape(sep) + r")(\*\w+\*)\."
    m = re.fullmatch(pattern, body)
    s.expect(m and len(rule.steps) == (1 if sep in body else 2), f"unexpected Boolean branches for {rule.name}")
    return truth(m[1]), truth(m[2])


def branch(name, arg, condition, yes, no):
    return f"""fn Strict::{name}({arg}) → Bool {{
    if Strict::{condition} {{ {yes} }} else {{ {no} }}
}}"""


def definition(rule):
    rule = rule.bind_parameters()
    if rule.clause == s.IS_STRICT:
        yes, no = cases(rule, "the source text matched by _node_ is strict mode code")
        return branch("is_strict", "node: Strict::Code", "mode(node)", yes, no)
    op = s.METHOD[rule.clause]
    if op == s.SCRIPT:
        yes, no = cases(rule, "|ScriptBody| is present and the Directive Prologue of |ScriptBody| "
                              "contains a Use Strict Directive")
        return branch("script", "body: Option<List<Strict::Item>>", "specified(body)", yes, no)
    if op == s.BODY:
        yes, no = cases(rule, "the Directive Prologue of |FunctionBody| contains a Use Strict Directive")
        return branch("function_body", "body: List<Strict::Item>", "contains(body)", yes, no)
    name = "arrow" if op == s.ARROW else "async_arrow"
    if rule.production == s.ALTERNATIVES[op][0]:
        m = re.fullmatch(r"1\. Return (\*\w+\*)\.", rule.steps[0])
        s.expect(m and len(rule.steps) == 1, "expected a single Boolean on an expression body")
        return f"fn Strict::{name}_expression → Bool {{ {truth(m[1])} }}"
    child = "FunctionBody" if op == s.ARROW else "AsyncFunctionBody"
    s.expect(rule.steps == (f"1. Return FunctionBodyContainsUseStrict of |{child}|.",),
             f"expected a call on the {child} child")
    # The single-child AsyncFunctionBody delegates to FunctionBody.
    return f"fn Strict::{name}_block(body: List<Strict::Item>) → Bool {{ Strict::function_body(body) }}"


def dispatch(rules):
    entries = [rule.name for rule in rules if rule.clause in s.METHOD]
    s.expect(sorted(entries) == sorted(name for cases in s.PRODUCTIONS.values() for name in cases.values()),
             "incomplete or duplicate strictness rules")
    parts = []
    for op, name in ((s.ARROW, "arrow"), (s.ASYNC, "async_arrow")):
        parts.append(f"""    fn {name}(body: Concise) → Bool {{
        match body {{
            ExpressionBody => {name}_expression,
            BlockBody(items) => {name}_block(items),
        }}
    }}""")
    return "namespace Strict {\n" + "\n\n".join(parts) + "\n}"
