"""Specialize IsLooselyEqual by its two language types.

Select the first applicable step *before* specializing recursive calls.
The only unknown type after specialization is the result of ToPrimitive.
All such continuations use the complete primitive subtable. No depth bound,
guess of a return type, or default result for an unsupported case.
"""
from dataclasses import dataclass
from itertools import product
import re

from call_sites import calls
from references import Reader, bit, one_return
from source import PARAMETER, PRODUCTIONS, parse

LABEL = '[id="step-abstract-equality-comparison-web-compat-insertion-point", normative-optional]'
PRIMITIVES = ("Undefined", "Null", "Boolean", "Number", "BigInt", "String", "Symbol")
TAGS = PRIMITIVES + ("Object",)
NAMES = {"Undefined": "PUndef", "Null": "PNull", "Boolean": "PBool"}
NUMERIC = {("Number", "BigInt"), ("BigInt", "Number")}


@dataclass(frozen=True)
class Atom:
    tag: str
    code: str

    def primitive(self):
        if self.tag == "Symbol":
            return f"SymbolId({self.code})"
        if self.tag not in PRIMITIVES:
            raise ValueError("expected a primitive")
        name = NAMES.get(self.tag, "P" + self.tag)
        return f"Plain({name})" if self.tag in ("Undefined", "Null") else f"Plain({name}({self.code}))"

    def value(self):
        if self.tag in ("Undefined", "Null"):
            return self.tag
        name = "Str" if self.tag == "String" else self.tag
        return f"{name}({self.code})"


@dataclass(frozen=True)
class Read:
    """One ? ToPrimitive followed by a total comparison of two primitives."""
    left: bool
    obj: Atom
    other: Atom


def cells(x, y, test):
    """The set of cells selected by a type guard, prior to shadowing."""
    if test == f"SameType({x}, {y}) is *true*":
        return {(t, t) for t in TAGS}
    if test == f"{x} is a BigInt and {y} is a Number, or if {x} is a Number and {y} is a BigInt":
        return NUMERIC
    meanings = {"*null*": {"Null"}, "*undefined*": {"Undefined"}, "an Object": {"Object"},
                "either a String, a Number, a BigInt, or a Symbol": {"String", "Number", "BigInt", "Symbol"},
                **{"a " + t: {t} for t in PRIMITIVES[2:]}}
    allowed = {x: TAGS, y: TAGS}
    for clause in test.split(" and "):
        var, _, ty = clause.partition(" is ")
        if var not in allowed or allowed[var] != TAGS or ty not in meanings:
            raise ValueError(f"unsupported type test {test}")
        allowed[var] = meanings[ty]
    return set(product(allowed[x], allowed[y]))


def mixed(x, y, step):
    # A later edition folds the finiteness test into the guard. The
    # fallback is false in both cases. Every BigInt is finite.
    a, b = step.branch[-2:]
    if (a.text != f"ℝ({x}) = ℝ({y})" or one_return(a.branch) != "*true*" or one_return([b]) != "*false*"):
        raise ValueError("expected comparison of the mathematical values")
    before = step.branch[:-2]
    if "a finite Number" in step.text:
        if before or step.text.count("a finite Number") != 2:
            raise ValueError("expected two finite Number guards")
    elif (len(before) != 1 or before[0].text != f"{x} is not finite or {y} is not finite"
          or one_return(before[0].branch) != "*false*"):
        raise ValueError("expected non-finite test")


def table(steps, x, y, web_host):
    dispatch = {}
    optional = set()
    for step in steps[:-1]:
        if step.text == f"{LABEL} {web_host}":
            guard = f"is an Object, {x} has an [[IsHTMLDDA]] internal slot"
            null = "is either *undefined* or *null*"
            expected = [f"{x} {guard}, and {y} {null}",
                        f"{x} {null}, {y} is an Object, and {y} has an [[IsHTMLDDA]] internal slot"]
            if (optional or [s.text for s in step.branch] != expected
                    or any(one_return(s.branch) != "*true*" for s in step.branch)):
                raise ValueError("expected both HTMLDDA tests")
            optional = {("Object", "Null"), ("Object", "Undefined"), ("Null", "Object"), ("Undefined", "Object")}
            if optional.intersection(dispatch):
                raise ValueError("shadowed HTMLDDA case")
            continue
        selected = cells(x, y, step.text.replace("a finite Number", "a Number"))
        if selected == NUMERIC:
            mixed(x, y, step)
        elif "a finite Number" in step.text:
            raise ValueError("unsupported use of finite Number")
        fresh = selected - dispatch.keys()
        if not fresh:
            raise ValueError(f"unreachable test {step.text}")
        for pair in fresh:
            dispatch[pair] = "numeric" if selected == NUMERIC else step
    if not optional or optional.intersection(dispatch) or one_return(steps[-1:]) != "*false*":
        raise ValueError("expected optional HTMLDDA cases falling through to false")
    return {p: ("web" if p in optional else dispatch.get(p)) for p in product(TAGS, repeat=2)}


def call(expr):
    sites = [s for s in calls(expr) if s.end == len(expr) and not s.base
             and expr[:s.start] == (s.marker + " " if s.marker else "")]
    if len(sites) != 1:
        raise ValueError(f"expected one operation in {expr}")
    return sites[0]


def operand(expr, env):
    if expr in env:
        return env[expr]
    site = call(expr)
    if len(site.args) != 1 or site.args[0] not in env:
        raise ValueError(f"unknown argument of {expr}")
    arg = env[site.args[0]]
    if site.name == "ToNumber" and site.marker == "!":
        if arg.tag == "String":
            return Atom("Number", f"{arg.code}.to_number(policy)")
        if arg.tag == "Boolean":
            return Atom("Number", f"JSNumber::of_boolean({arg.code})")
    if site.name == "ToPrimitive" and site.marker == "?" and arg.tag == "Object":
        return Atom("Converted", arg.code)
    raise ValueError(f"unsupported {expr} on {arg.tag}")


def specialize(rule, web_host):
    (x, _), (y, _) = rule.parameters
    dispatch = table(parse(rule), x, y, web_host)

    def resolve(a, b, visited=()):
        pair = (a.tag, b.tag)
        if pair in visited:
            raise ValueError(f"non-decreasing recursive comparison {visited + (pair,)}")
        step = dispatch[pair]
        if not step:
            return "false"
        if step == "web":
            return "web"
        if step == "numeric":
            n, k = (a, b) if a.tag == "Number" else (b, a)
            return f"JSNumber::equals_integer({n.code}, {k.code})"
        env = {x: a, y: b}
        body = step.branch
        parsed = None
        if pair == ("BigInt", "String"):
            if len(body) != 3:
                raise ValueError("expected StringToBigInt and a check for undefined")
            let, guard, last = body
            match = re.fullmatch(rf"Let ({PARAMETER.pattern}) be StringToBigInt\({re.escape(y)}\)", let.text)
            if (not match or let.branch or match[1] in env or guard.text != f"{match[1]} is *undefined*"
                    or one_return(guard.branch) != "*false*"):
                raise ValueError("unchecked StringToBigInt result")
            parsed = b.code
            env[match[1]] = Atom("BigInt", "n")
            body = (last,)
        value = one_return(body)
        if not parsed and value in ("*true*", "*false*"):
            return bit(value)
        site = call(value)
        if len(site.args) != 2:
            raise ValueError(f"expected two arguments of {value}")
        left, right = (operand(expr, env) for expr in site.args)
        if not parsed and site.name == "IsStrictlyEqual" and not site.marker and site.args == (x, y):
            return f"Value::is_strictly_equal({a.value()}, {b.value()})"
        if site.name != "IsLooselyEqual" or site.marker not in ("?", "!"):
            raise ValueError(f"expected a marked comparison in {value}")
        if "Converted" in (left.tag, right.tag):
            # The effect of evaluating an argument precedes the ! on
            # the outer call. It cannot be hidden by that assertion.
            first = left.tag == "Converted"
            obj, other = (left, right) if first else (right, left)
            if parsed or site.marker != "!" or other.tag not in PRIMITIVES:
                raise ValueError("expected a total comparison after ToPrimitive")
            return Read(first, Atom("Object", obj.code), other)
        result = resolve(left, right, visited + (pair,))
        if isinstance(result, Read) and site.marker != "?":
            raise ValueError(f"{pair}: ! IsLooselyEqual can throw while converting the Object")
        if parsed:
            if not isinstance(result, str) or result == "web":
                raise ValueError("effect after StringToBigInt")
            return (f"match {parsed}.to_bigint() {{\n                None => false,\n"
                    f"                Some(n) => {result},\n            }}")
        return result

    # Every entry is checked even when several share a generated arm.
    return {(a, b): resolve(Atom(a, "a"), Atom(b, "b")) for a, b in product(TAGS, repeat=2)}


def prepare(tag, obj_left, action):
    if action == "web":
        return "None"
    name, var = ("a", "b") if obj_left else ("b", "a")
    if not isinstance(action, Read) or action.left != obj_left or action.obj != Atom("Object", name):
        raise ValueError(f"expected one conversion on the Object side of {tag}")
    # Rebind only the input variable, leaving the ToNumber call intact.
    expr = re.sub(rf"\b{var}\b", "p", action.other.primitive())
    return f"Some({expr})"


def comparison(rule, web_host):
    entries = specialize(rule, web_host)
    pure = []
    prepare_arms = []
    for x in PRIMITIVES:
        for y in PRIMITIVES:
            answer = entries[x, y]
            if not isinstance(answer, str) or answer == "web":
                raise ValueError(f"effect on primitive inputs {x}, {y}")
            if answer == "false":
                continue
            first, second = Atom(x, "a").primitive(), Atom(y, "b").primitive()
            start = f"        ({first}, {second}) => "
            sep = "\n            " if len(start + answer) >= 120 else " "
            pure.append(start.rstrip() + sep + answer + ",")
        left = prepare(x, True, entries["Object", x])
        right = prepare(x, False, entries[x, "Object"])
        if left != right:
            raise ValueError(f"different conversions against an object for {x}")
        prepare_arms.append(f'        {Atom(x, "p").primitive()} => {left},')
    both = entries["Object", "Object"]
    if not isinstance(both, str) or both == "web":
        raise ValueError("expected a pure comparison of two objects")
    return """fn Primitive::loose(x, y: Primitive, policy: NumericText::Policy) → Bool {
    match (x, y) {
""" + "\n".join(pure) + """
        _ => false,
    }
}

fn Primitive::against_object(input: Primitive) → Option<Primitive> {
    match input {
""" + "\n".join(prepare_arms) + """
    }
}

fn Calls::loosely_equal<S>(
    vm: Calls<S>,
    host: Host,
    symbol: ℕ,
    policy: NumericText::Policy,
    x, y: Value,
) → Eval<S, Bool> {
    match (x.split(), y.split()) {
        (Inl(a), Inl(b)) => Eval::pure(a.loose(b, policy)),
        (Inr(a), Inr(b)) => Eval::pure(""" + both + """),
        (Inr(id), Inl(b)) => match b.against_object() {
            None => Eval::pure(host.marked(Object(id))),
            Some(q) => vm.to_primitive(symbol, Object(id), None).map(λ p => p.loose(q, policy)),
        },
        (Inl(a), Inr(id)) => match a.against_object() {
            None => Eval::pure(host.marked(Object(id))),
            Some(p) => vm.to_primitive(symbol, Object(id), None).map(λ q => p.loose(q, policy)),
        },
    }
}"""


def evaluation(rule):
    r = Reader(rule)

    def read(node):
        ref = r.bind(f"? Evaluation of |{node}|")
        return r.bind(f"? GetValue({ref})")

    left = read("EqualityExpression")
    right = read("RelationalExpression")
    call = f"? IsLooselyEqual({right}, {left})"
    method = PRODUCTIONS[rule.clause][rule.production]
    if rule.name == "==":
        r.expect(f"Return {call}.")
        result = "equal"
    else:
        test = r.bind(call)
        step = r.take()
        guard = f"If {test} is *true*, return *false*."
        if step == guard:
            r.expect("Return *true*.")
        elif step != guard + " Otherwise, return *true*.":
            raise ValueError("expected negation of the comparison")
        result = "! equal"
    r.finish()
    return f"""fn Calls::{method}<S>(
    vm: Calls<S>,
    host: Host,
    symbol: ℕ,
    policy: NumericText::Policy,
    left, right: Operand<S>,
) → Eval<S, Value> {{
    let l_ref <- left;
    let l_val <- l_ref.get_value();
    let r_ref <- right;
    let r_val <- r_ref.get_value();
    let equal <- vm.loosely_equal(host, symbol, policy, r_val, l_val);
    Eval::pure(Boolean({result}))
}}"""
