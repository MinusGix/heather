"""Read one unfolding, independently of the tag specializer.

This reader preserves source order and every completion marker. The
two Boolean modes are parameters so the proof can compare all four
possible repairs. Reject changes outside the supported control flow.
"""
import re

from references import Reader, bit

MODE = {"?": "Propagate", "!": "AssertNormal"}
OPTIONAL = '[id="step-abstract-equality-comparison-web-compat-insertion-point", normative-optional]'


def read(rule, web_host):
    r = Reader(rule)
    x, y = r.names["_x_"], r.names["_y_"]

    def branch(guard, depth=0):
        answer, = r.match(re.escape(f"If {guard}, return ") + r"(\*true\*|\*false\*)\.", depth)
        return bit(answer)

    def recursive(prefix, args, depth=0):
        mark, = r.match(re.escape(prefix) + r"([?!]) " + re.escape(f"IsLooselyEqual({args})."), depth)
        return MODE[mark]

    def conversion(guard, target, operation):
        right = target == y
        prefix = f"If {guard}, return "
        conversion = re.escape(f"{operation}({target})")
        before, after = (re.escape(x + ", "), "") if right else ("", re.escape(", " + y))
        outer, inner = r.match(re.escape(prefix) + r"([?!]) IsLooselyEqual\("
                               + before + r"([?!]) " + conversion + after + r"\)\.")
        return MODE[outer], MODE[inner]

    r.expect(f"If SameType({x}, {y}) is *true*, then")
    r.expect(f"Return IsStrictlyEqual({x}, {y}).", 1)
    nu = branch(f"{x} is *null* and {y} is *undefined*")
    un = branch(f"{x} is *undefined* and {y} is *null*")
    r.expect(f"{OPTIONAL} If {web_host}, then")
    marked_x = branch(f"{x} is an Object, {x} has an [[IsHTMLDDA]] internal slot, "
                      f"and {y} is either *undefined* or *null*", 1)
    marked_y = branch(f"{x} is either *undefined* or *null*, {y} is an Object, "
                      f"and {y} has an [[IsHTMLDDA]] internal slot", 1)
    ns, by_y = conversion(f"{x} is a Number and {y} is a String", y, "ToNumber")
    sn, by_x = conversion(f"{x} is a String and {y} is a Number", x, "ToNumber")
    r.expect(f"If {x} is a BigInt and {y} is a String, then")
    n = r.bind(f"StringToBigInt({y})", 1)
    invalid = branch(f"{n} is *undefined*", 1)
    success = recursive("Return ", f"{x}, {n}", 1)
    swap = recursive(f"If {x} is a String and {y} is a BigInt, return ", f"{y}, {x}")
    left, number_x = conversion(f"{x} is a Boolean", x, "ToNumber")
    right, number_y = conversion(f"{y} is a Boolean", y, "ToNumber")
    types = "either a String, a Number, a BigInt, or a Symbol"
    after_y, prim_y = conversion(f"{x} is {types} and {y} is an Object", y, "ToPrimitive")
    after_x, prim_x = conversion(f"{x} is an Object and {y} is {types}", x, "ToPrimitive")
    r.expect(f"If {x} is a BigInt and {y} is a Number, or if {x} is a Number and {y} is a BigInt, then")
    r.expect(f"If {x} is not finite or {y} is not finite, return *false*.", 1)
    r.expect(f"If ℝ({x}) = ℝ({y}), return *true*.", 1)
    r.expect("Return *false*.", 1)
    default, = r.match(r"Return (\*true\*|\*false\*)\.")
    fallback = bit(default)
    r.finish()
    program = f"""    fn scalar(x: Value) → Bool {{
        match x {{
            Str(_) => true,
            Number(_) => true,
            BigInt(_) => true,
            Symbol(_) => true,
            _ => false,
        }}
    }}

    fn body<S>(
        vm: Calls<S>,
        host: Host,
        symbol: ℕ,
        policy: NumericText::Policy,
        on_x, on_y: Mode,
        x, y: Value,
    ) → Plan<S> {{
        if x.same_type(y) {{
            return Ready(Answer(x.is_strictly_equal(y)));
        }}
        if x == Null && y == Undefined {{
            return Ready(Answer({nu}));
        }}
        if x == Undefined && y == Null {{
            return Ready(Answer({un}));
        }}
        if (y == Undefined || y == Null) && host.marked(x) {{
            return Ready(Answer({marked_x}));
        }}
        if (x == Undefined || x == Null) && host.marked(y) {{
            return Ready(Answer({marked_y}));
        }}
        let numeric := λ (v: Value) => vm.to_number(symbol, policy, v).map(Number);
        let primitive := λ (v: Value) => vm.to_primitive(symbol, v, None).map(Primitive::value);
        match (x, y) {{
            (Number(_), Str(_)) => Convert({by_y}, numeric(y), λ n => Again({ns}, x, n)),
            (Str(_), Number(_)) => Convert({by_x}, numeric(x), λ n => Again({sn}, n, y)),
            (BigInt(_), Str(s)) => match s.to_bigint() {{
                None => Ready(Answer({invalid})),
                Some(k) => Ready(Again({success}, x, BigInt(k))),
            }},
            (Str(_), BigInt(_)) => Ready(Again({swap}, y, x)),
            (Boolean(_), _) => Convert({number_x}, numeric(x), λ n => Again(on_x, n, y)),
            (_, Boolean(_)) => Convert({number_y}, numeric(y), λ n => Again(on_y, x, n)),
            (_, Object(_)) => if scalar(x) {{
                Convert({prim_y}, primitive(y), λ v => Again({after_y}, x, v))
            }} else {{
                Ready(Answer({fallback}))
            }},
            (Object(_), _) => if scalar(y) {{
                Convert({prim_x}, primitive(x), λ v => Again({after_x}, v, y))
            }} else {{
                Ready(Answer({fallback}))
            }},
            (BigInt(k), Number(n)) => Ready(Answer(JSNumber::equals_integer(n, k))),
            (Number(n), BigInt(k)) => Ready(Answer(JSNumber::equals_integer(n, k))),
            _ => Ready(Answer({fallback})),
        }}
    }}"""
    return program, left, right


def generate(raw, edited, web_host):
    program, old_x, old_y = read(raw, web_host)
    effective, new_x, new_y = read(edited, web_host)
    if effective != program:
        raise ValueError("expected edits confined to the Boolean completion markers")
    return f"""namespace LooseSpec {{
{program}

    fn source<S>(vm: Calls<S>, host: Host, symbol: ℕ, policy: NumericText::Policy) → Value → Value → Plan<S> {{
        body(vm, host, symbol, policy, {old_x}, {old_y})
    }}

    fn corrected<S>(vm: Calls<S>, host: Host, symbol: ℕ, policy: NumericText::Policy) → Value → Value → Plan<S> {{
        body(vm, host, symbol, policy, {new_x}, {new_y})
    }}
}}"""
