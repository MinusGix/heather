"""Translate ESMeta's structured Evaluation bodies to ReadRule witnesses.

This path uses no source-line parser or printed ESMeta steps. Only the
production, the name of the Heather operation and the value model are shared.
"""
import re

import identifier_grammar
from source import PRODUCTIONS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unwrap(node, tag):
    require(isinstance(node, dict) and node.keys() == {tag}, f"expected {tag}")
    return node[tag]


def variable(node):
    var = unwrap(node, "Variable")
    require(var["nt"] is None, "unexpected nonterminal binding")
    return var["name"]


def reference(node):
    return variable(unwrap(node, "ReferenceExpression")["ref"])


def operation(expr):
    op = unwrap(expr, "InvokeAbstractOperationExpression")
    require(op["tag"] == {"None": {}}, "unexpected operation tag")
    return op["name"], op["args"]


def checked(expr):
    call = unwrap(expr, "ReturnIfAbruptExpression")
    require(call["check"] is True, "expected ? before an effectful call")
    return call["expr"]


def block(node, *, anchors=False):
    if "BlockStep" not in node:
        return [node]
    return substeps(unwrap(node, "BlockStep")["block"], anchors=anchors)


def substeps(body, *, anchors=False):
    steps = unwrap(body, "StepBlock")["steps"]
    result = []
    for item in steps:
        sub = unwrap(item, "SubStep")
        if sub["directive"] is not None:
            directive = unwrap(sub["directive"], "Directive")
            require(anchors and directive["name"] == "id" and len(directive["values"]) == 1
                    and re.fullmatch(r"[a-z0-9-]+", directive["values"][0]), "unsupported directive")
        result.append(sub["step"])
    return result


def evaluation_production(head, grammar):
    """Resolve ESMeta's numeric alternative against the grammar from the same extraction."""
    op = unwrap(head, "SyntaxDirectedOperationHead")
    require(op["methodName"] == "Evaluation" and op["isStatic"] is False and op["withParams"] == []
            and op["retTy"] == "unknown", "unexpected Evaluation header")
    target = unwrap(op["target"], "Target")
    lhs, index = target["lhsName"], target["idx"]
    sub = target["subIdx"]
    require(type(sub) is int and sub >= 0, "unexpected optional symbols in production")
    headers = re.findall(rf"^{re.escape(lhs)}(?:\[\w+(?:, \w+)*\])? :\n((?:  [^\n]+\n)+)",
                         grammar, re.MULTILINE)
    require(len(headers) == 1, f"missing or ambiguous grammar for {lhs}")
    alternatives = headers[0].splitlines()
    require(type(index) is int and 0 <= index < len(alternatives), f"invalid alternative for {lhs}")
    # Evaluation headers in ecmarkup omit the grammar parameters. Compare
    # the full sequence of terminals and nonterminals in their notation.
    rhs = re.sub(r"(?<=\w)\[[?+~]\w+(?:, [?+~]\w+)*\]", "", alternatives[index].strip())
    if lhs == "IdentifierReference":
        require(tuple(line.strip() for line in alternatives) == identifier_grammar.CONDITIONAL,
                "expected the Yield and Await grammar guards")
        rhs = tuple(identifier_grammar.variants(lhs))[index].rhs
    # A single optional nonterminal has absence and presence variants.
    # Do not guess bit ordering for a production with several optionals.
    parts = rhs.split()
    optional = [i for i, part in enumerate(parts) if re.fullmatch(r"\w+\?", part)]
    require(len(optional) <= 1 and sub <= len(optional), "unexpected optional symbols in production")
    if optional:
        i = optional[0]
        parts[i:i + 1] = [parts[i][:-1]] if sub else []
    return f"{lhs} : {' '.join(parts) or '[empty]'}"


def witness(algorithm, parsed, grammar):
    """Make a concrete rule and an agreement theorem for all its operands."""
    production = evaluation_production(parsed["head"], grammar)
    require(production == algorithm.production, f"unexpected production {production}")
    _, rhs = production.split(" : ")
    terms = [term for term in rhs.split() if not term.startswith("`")]
    slots = {}
    for i, term in enumerate(terms):
        ordinal = terms[:i].count(term) + 1 if terms.count(term) > 1 else None
        slots[term, ordinal] = f"p{i}"
    host = False

    def operand(expr):
        op = unwrap(checked(expr), "InvokeSyntaxDirectedOperationExpression")
        base = unwrap(op["base"], "NonterminalLiteral")
        require(op["name"] == "Evaluation" and not op["args"] and not base["flags"]
                and op["prefix"] is None and op["tag"] == {"None": {}}, "unsupported syntax-directed call")
        return slots[base["name"], base["ordinal"]]

    def pure(expr, env):
        nonlocal host
        if "ReferenceExpression" in expr:
            return env[reference(expr)]
        if expr == {"TrueLiteral": {}}:
            return "true", "boolean"
        if expr == {"FalseLiteral": {}}:
            return "false", "boolean"
        if expr == {"UndefinedLiteral": {}}:
            return "Undefined", "value"
        name, args = operation(expr)
        values = [pure(arg, env) for arg in args]
        require(all(kind == "value" for _, kind in values), f"expected values in {name}")
        match name, [v for v, _ in values]:
            case "IsStrictlyEqual", [a, b]:
                return f"{a}.is_strictly_equal({b})", "boolean"
            case "ToBoolean", [x]:
                host = True
                return f"host.to_boolean({x})", "boolean"
        raise ValueError(f"unsupported abstract operation {name}")

    def guard(node, env):
        cond = unwrap(node, "IsAreCondition")
        arg, = cond["left"]
        test, kind = pure(arg, env)
        match kind, cond["negation"], cond["right"]:
            case "boolean", False, [{"TrueLiteral": {}}]:
                return test
            case "boolean", False, [{"FalseLiteral": {}}]:
                return f"! {test}"
            case "value", True, [{"UndefinedLiteral": {}}, {"NullLiteral": {}}]:
                return f"! ({test} == Undefined || {test} == Null)"
        raise ValueError("unsupported condition")

    def rule(steps, env):
        nonlocal host
        require(steps, "missing return")
        first, *rest = steps
        if "IfStep" in first:
            branch = unwrap(first, "IfStep")
            require(branch["elseStep"] is None, "unexpected else")
            test = guard(branch["cond"], env)
            yes = rule(block(branch["thenStep"]), env)
            no = rule(rest, env)
            return f"Branch({test}, {yes}, {no})"
        if "ReturnStep" in first:
            require(not rest, "steps following a return")
            value, kind = pure(unwrap(first, "ReturnStep")["expr"], env)
            return f"Yield(Boolean({value}))" if kind == "boolean" else f"Yield({value})"
        let = unwrap(first, "LetStep")
        var = variable(let["variable"])
        require(var not in env, "shadowed variable")
        if "ReturnIfAbruptExpression" not in let["expr"]:
            return rule(rest, {**env, var: pure(let["expr"], env)})

        # Only collapse Evaluation and GetValue when the second step
        # actually reads the result of the first, with both ? checks.
        position = operand(let["expr"])
        require(rest, "unread reference")
        read, *tail = rest
        tag, = read
        require(tag in ("LetStep", "PerformStep", "ReturnStep"), "expected a read")
        expr = read[tag]["expr"]
        convert = "InvokeAbstractOperationExpression" in expr
        if convert:
            name, (expr,) = operation(expr)
            require(name == "ToBoolean" and tag == "LetStep", "unexpected conversion")
            host = True
        name, (arg,) = operation(checked(expr))
        require(name == "GetValue" and reference(arg) == var, "expected GetValue of the preceding reference")
        if tag == "ReturnStep":
            require(not tail, "steps following a return")
            return f"Read({position})"
        if tag == "PerformStep":
            return f"Take({position}, λ _ => {rule(tail, env)})"
        dest = variable(read[tag]["variable"])
        require(dest != var and dest not in env, "shadowed value")
        # Only names generated here enter the resulting Heather source.
        v = f"v{len(env)}"
        value = (f"host.to_boolean({v})", "boolean") if convert else (v, "value")
        return f"Take({position}, λ {v} => {rule(tail, {**env, dest: value})})"

    tree = rule(block(parsed["body"]), {})
    method = PRODUCTIONS[algorithm.clause][algorithm.production]
    params = ("host: Host, " if host else "") + ", ".join(slots.values()) + ": Operand<S>"
    args = (["host"] if host else []) + list(slots.values())
    call = f"{args[0]}.{method}({', '.join(args[1:])})"
    return f"""// {algorithm.production}
fn read_{method}<S>({params}) → ReadRule<Operand<S>> {{
    {tree}
}}

theorem {method}_agrees<S>({params}):
    read_{method}({', '.join(args)}).interpret(λ x => x) = {call}
{{
    Refl()
}}"""
