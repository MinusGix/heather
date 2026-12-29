"""Lower the UTF-16 fragment with explicit arithmetic and control-flow checks.

The shared scan is justified by UTF16::advance. It can consume one or two
units only. Every return of CodePointAt must establish that invariant.
"""
import re

from references import Reader
from unicode_steps import HIGH, LOW, PAIR, REPLACEMENT, VAR

REPAIR = "String.prototype.toWellFormed"


def formula(r, pattern, expected):
    # Read the actual literals. The arithmetic proofs in unicode_data apply
    # only at these endpoints. Reject changes before emitting any code.
    name, *args = r.match(rf"Let ({VAR}) be {pattern.pattern}\.")
    if name in r.bound:
        raise ValueError(f"duplicate binding {name}")
    r.bound.add(name)
    if tuple(args) != expected:
        raise ValueError(f"step {r.index}: unsupported operands for UTF-16 arithmetic: {args}")
    return name, [n.lower() for n in args if n.startswith("0x")]


def encode(r):
    cp = r.names["_cp_"]
    r.expect(f"Assert: 0 ≤ {cp} ≤ 0x10FFFF.")
    r.expect(f"If {cp} ≤ 0xFFFF, return the String value consisting of the code unit whose numeric value is {cp}.")
    high, (base, divisor, start) = formula(r, HIGH, (cp, "0x10000", "0x400", "0xD800"))
    low, (offset, modulus, end) = formula(r, LOW, (cp, "0x10000", "0x400", "0xDC00"))
    r.expect(f"Return the string-concatenation of {high} and {low}.")
    return f"""fn UTF16::first(c: JSCodePoint, wide: {base} <= c.value) → CodeUnit {{
    CodeUnit::literal((c.value - {base}) / {divisor} + {start}, within(_, high(c, wide).right))
}}

fn UTF16::second(c: JSCodePoint, wide: {offset} <= c.value) → CodeUnit {{
    CodeUnit::literal((c.value - {offset}) % {modulus} + {end}, within_more(_, low(c, wide).right))
}}

fn UTF16::encode(c: JSCodePoint) → List<CodeUnit> {{
    if bmp: c.value <= 0xffff {{
        [CodeUnit::literal(c.value, small(c.value, bmp))]
    }} else {{
        have wide := large(c.value, bmp);
        [first(c, wide), second(c, wide)]
    }}
}}"""


def concatenate(r):
    text = r.names["_text_"]
    result = r.bind("the empty String")
    cp, = r.match(rf"For each code point ({VAR}) of {text}, do")
    if cp in r.bound:
        raise ValueError(f"duplicate iteration variable {cp}")
    r.expect(f"Set {result} to the string-concatenation of {result} and UTF16EncodeCodePoint({cp}).", 1)
    r.expect(f"Return {result}.")
    return """fn UTF16::encode_all(cs: List<JSCodePoint>) → List<CodeUnit> {
    match cs {
        [] => [],
        [c, ..rest] with (more) => encode(c) ++ more,
    }
}

fn UTF16::to_string(cs: List<JSCodePoint>, fits: ∥encode_all(cs).len() < 2 ^ 53∥) → JSString {
    JSString::units(encode_all(cs), fits)
}"""


def pair(r):
    lead, trail = r.names["_lead_"], r.names["_trail_"]
    r.expect(f"Assert: {lead} is a leading surrogate and {trail} is a trailing surrogate.")
    cp, (high, width, low, base) = formula(r, PAIR, (lead, "0xD800", "0x400", trail, "0xDC00", "0x10000"))
    r.expect(f"Return the code point {cp}.")
    return f"""fn UTF16::pair(x, y: CodeUnit, a: lead(x), b: trail(y)) → JSCodePoint {{
    Restricted::mk((x.value - {high}) * {width} + (y.value - {low}) + {base}, paired(x, y, a, b))
}}"""


def record(r, cp, depth, units, unpaired, code="c"):
    width, flag = r.match(rf"Return the Record {{ \[\[CodePoint\]\]: {cp}, \[\[CodeUnitCount\]\]: ([12]), "
                          r"\[\[IsUnpairedSurrogate\]\]: \*(true|false)\* }\.", depth)
    if int(width) != units or (flag == "true") != unpaired:
        raise ValueError(f"step {r.index}: inconsistent code unit count or unpaired flag")
    return f"Info::mk({code}, {width}, {flag})"


def at(r):
    s, pos = r.names["_string_"], r.names["_position_"]
    size = r.bind(f"the length of {s}")
    r.expect(f"Assert: {pos} ≥ 0 and {pos} &lt; {size}.")
    x = r.bind(f"the code unit at index {pos} within {s}")
    cp = r.bind(f"the code point whose numeric value is the numeric value of {x}")
    r.expect(f"If {x} is neither a leading surrogate nor a trailing surrogate, then")
    plain = record(r, cp, 1, 1, False)
    r.expect(f"If {x} is a trailing surrogate or {pos} + 1 = {size}, then")
    lone = record(r, cp, 1, 1, True)
    y = r.bind(f"the code unit at index {pos} + 1 within {s}")
    r.expect(f"If {y} is not a trailing surrogate, then")
    broken = record(r, cp, 1, 1, True)
    r.expect(f"Set {cp} to UTF16SurrogatePairToCodePoint({x}, {y}).")
    joined = record(r, cp, 0, 2, False, "pair(x, y, by ground, by ground)")
    return f"""fn UTF16::read(x: CodeUnit, next: Option<CodeUnit>) → Info {{
    let c := point(x);
    if normal: ! lead(x) && ! trail(x) {{
        {plain}
    }} else if low: trail(x) {{
        {lone}
    }} else {{
        match next {{
            None => {lone},
            Some(y) => if wrong: ! trail(y) {{
                {broken}
            }} else {{
                {joined}
            }},
        }}
    }}
}}

fn UTF16::at_index(s: JSString, i: ℕ, inside: ∥i < s.value.len()∥) → Info {{
    read(at(s.value, i, inside), s.value.get(i + 1))
}}"""


def cursor(r, string, *, accumulate=False):
    length = r.bind(f"the length of {string}")
    index = r.bind("0")
    result = r.bind("the empty String") if accumulate else None
    r.expect(f"Repeat, while {index} &lt; {length},")
    item = r.bind(f"CodePointAt({string}, {index})", 1)
    return index, item, result


def advance(r, index, item):
    r.expect(f"Set {index} to {index} + {item}.[[CodeUnitCount]].", 1)


def points(r):
    result = r.bind("a new empty List")
    index, item, _ = cursor(r, r.names["_string_"])
    r.expect(f"Append {item}.[[CodePoint]] to {result}.", 1)
    advance(r, index, item)
    r.expect(f"Return {result}.")
    return """fn UTF16::scan(xs: List<CodeUnit>) → Bool → List<Info> {
    match xs {
        [] => λ _ => [],
        [x, ..rest] with (more) => λ skip => if skip {
            more(false)
        } else {
            let info := read(x, rest.head());
            [info, ..more(info.count == 2)]
        },
    }
}

fn UTF16::records(xs: List<CodeUnit>) → List<Info> { scan(xs, false) }

fn UTF16::points(xs: List<CodeUnit>) → List<JSCodePoint> { records(xs).map(λ info => info.code) }"""


def well(r):
    index, item, _ = cursor(r, r.names["_string_"])
    r.expect(f"If {item}.[[IsUnpairedSurrogate]] is *true*, return *false*.", 1)
    advance(r, index, item)
    r.expect("Return *true*.")
    return """fn UTF16::well(xs: List<CodeUnit>) → Bool { records(xs).all(λ info => ! info.unpaired) }"""


def require(r):
    arg = r.names["_argument_"]
    r.expect(f"If {arg} is either *undefined* or *null*, throw a *TypeError* exception.")
    r.expect("Return ~unused~.")
    return """fn Calls::require_object_coercible<S>(vm: Calls<S>, arg: Value) → Eval<S, Unit> {
    if arg == Undefined || arg == Null { vm.ops.error(TypeError) } else { Eval::pure(()) }
}"""


def receiver(r):
    value = r.bind("the *this* value")
    r.expect(f"Perform ? RequireObjectCoercible({value}).")
    return r.bind(f"? ToString({value})")


def method(name, result, expression):
    return f"""fn Calls::{name}<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, receiver: Value) → Eval<S, {result}> {{
    let _ <- vm.require_object_coercible(receiver);
    let s <- vm.to_string(symbol, digits, receiver);
    Eval::pure({expression})
}}"""


def check(r):
    s = receiver(r)
    r.expect(f"Return IsStringWellFormedUnicode({s}).")
    return method("is_well_formed", "Bool", "UTF16::well(s.value)")


def repair(r):
    index, item, result = cursor(r, receiver(r), accumulate=True)
    r.expect(f"If {item}.[[IsUnpairedSurrogate]] is *true*, then", 1)
    prefix = f"Set {result} to the string-concatenation of {result} and "
    code, = r.match(re.escape(prefix) + REPLACEMENT.pattern + r"\.", 2)
    if code != "0xFFFD":
        raise ValueError("expected U+FFFD for the replacement character")
    r.expect("Else,", 1)
    r.expect(f"{prefix}UTF16EncodeCodePoint({item}.[[CodePoint]]).", 2)
    advance(r, index, item)
    r.expect(f"Return {result}.")
    return f"""fn UTF16::substitute → CodeUnit {{ CodeUnit::literal({code.lower()}) }}

fn UTF16::rebuild(rs: List<Info>) → List<CodeUnit> {{
    match rs {{
        [] => [],
        [info, ..rest] with (more) =>
            (if info.unpaired {{ [substitute] }} else {{ encode(info.code) }}) ++ more,
    }}
}}

fn UTF16::repair(xs: List<CodeUnit>) → List<CodeUnit> {{ rebuild(records(xs)) }}"""


def clean():
    # The result bound depends on the proof over the generated repair loop.
    return """fn UTF16::clean(s: JSString) → JSString {
    JSString::units(repair(s.value), { rw(UTF16::length); s.valid })
}

""" + method("to_well_formed", "JSString", "UTF16::clean(s)")


READERS = {
    "UTF16EncodeCodePoint": encode, "CodePointsToString": concatenate,
    "UTF16SurrogatePairToCodePoint": pair, "CodePointAt": at, "StringToCodePoints": points,
    "IsStringWellFormedUnicode": well, "RequireObjectCoercible": require,
    "String.prototype.isWellFormed": check, REPAIR: repair,
}


def operation(rule):
    r = Reader(rule)
    body = READERS[rule.name](r)
    r.finish()
    return body


def previous_coercion(rule):
    """Compare at the continuation, since the success types differ."""
    r = Reader(rule)
    arg = r.names["_argument_"]
    r.expect(f"If {arg} is either *undefined* or *null*, throw a *TypeError* exception.")
    r.expect(f"Return {arg}.")
    r.finish()
    return """fn coercible_2025<S>(vm: Calls<S>, x: Value) → Eval<S, Value> {
    if x == Undefined || x == Null { vm.ops.error(TypeError) } else { Eval::pure(x) }
}

theorem coercible_2025_agrees<S, A>(vm: Calls<S>, x: Value, k: Value → Eval<S, A>, s: S):
    coercible_2025(vm, x).bind(k).run(s) = vm.require_object_coercible(x).bind(λ _ => k(x)).run(s)
{
    match x {
        Undefined => Refl(),
        Null => Refl(),
        _ => Refl(),
    }
}"""


def previous_method(rule):
    name, result, action = (("to_well_formed", "JSString", "UTF16::clean") if rule.name == REPAIR
                            else ("is_well_formed", "Bool", "λ text => UTF16::well(text.value)"))
    return f"""theorem {name}_2025_agrees<S>(vm: Calls<S>, symbol: ℕ, digits: DecimalFormat, x: Value, s: S):
    coercible_2025(vm, x).bind(λ arg => vm.to_string(symbol, digits, arg).map({action})).run(s) =
        vm.{name}(symbol, digits, x).run(s)
{{
    coercible_2025_agrees<S, {result}>(vm, x, λ arg => vm.to_string(symbol, digits, arg).map({action}), s)
}}"""
