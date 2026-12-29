"""Translate the typed callers of the two numeric grammars."""
from references import Reader


def parse_text(r, integer):
    goal = "StringIntegerLiteral" if integer else "StringNumericLiteral"
    value = r.names["_str_"]
    literal = r.bind(f"ParseText({value}, |{goal}|)")
    failure = "*undefined*" if integer else "*NaN*"
    r.expect(f"If {literal} is a List of errors, return {failure}.")
    if integer:
        mv = r.bind(f"the MV of {literal}")
        r.expect(f"Assert: {mv} is an integer.")
        r.expect(f"Return ℤ({mv}).")
        # The codomain of mv discharges the assertion. Only a successful
        # StringIntegerLiteral parse reaches this conversion.
        return """fn JSString::to_bigint(text: JSString) → Option<ℤ> {
    NumericText::pick(text, NumericText::for_integer).map(NumericText::mv)
}"""
    r.expect(f"Return the StringNumericValue of {literal}.")
    return """fn JSString::to_number(text: JSString, policy: NumericText::Policy) → JSNumber {
    match NumericText::pick(text, NumericText::for_number) {
        None => JSNumber::nan,
        Some(p) => NumericText::string_numeric_value(policy, p),
    }
}"""


def number(r):
    value = r.names["_argument_"]
    r.expect(f"If {value} is a Number, return {value}.")
    r.expect(f"If {value} is either a Symbol or a BigInt, throw a *TypeError* exception.")
    r.expect(f"If {value} is *undefined*, return *NaN*.")
    r.expect(f"If {value} is either *null* or *false*, return *+0*<sub>𝔽</sub>.")
    r.expect(f"If {value} is *true*, return *1*<sub>𝔽</sub>.")
    r.expect(f"If {value} is a String, return StringToNumber({value}).")
    r.expect(f"Assert: {value} is an Object.")
    first = r.bind(f"? ToPrimitive({value}, ~number~)")
    r.expect(f"Assert: {first} is not an Object.")
    r.expect(f"Return ? ToNumber({first}).")
    # The object arm recurs only on a primitive. The two pure paths
    # needed by IsLooselyEqual are also available separately.
    return """fn JSNumber::of_boolean(b: Bool) → JSNumber {
    if b { JSNumber::one } else { JSNumber::zero(false) }
}

fn Primitive::as_number(p: Primitive, policy: NumericText::Policy) → Option<JSNumber> {
    match p {
        Plain(PNumber(n)) => Some(n),
        SymbolId(_) => None,
        Plain(PBigInt(_)) => None,
        Plain(PUndef) => Some(JSNumber::nan),
        Plain(PNull) => Some(JSNumber::zero(false)),
        Plain(PBool(b)) => Some(JSNumber::of_boolean(b)),
        Plain(PString(text)) => Some(text.to_number(policy)),
    }
}

fn Calls::to_number<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, input: Value) → Eval<S, JSNumber> {
    let convert := λ (p: Primitive) => match p.as_number(policy) {
        None => vm.ops.error(TypeError),
        Some(n) => Eval::pure(n),
    };
    match input.split() {
        Inl(p) => convert(p),
        Inr(_) => vm.to_primitive(symbol, input, Some(NumberHint)).bind(convert),
    }
}"""


def numeric_operation(rule):
    r = Reader(rule)
    if rule.name in ("StringToBigInt", "StringToNumber"):
        code = parse_text(r, rule.name == "StringToBigInt")
    elif rule.name == "ToNumber":
        code = number(r)
    else:
        raise ValueError(f"unknown numeric conversion {rule.name}")
    r.finish()
    return code
