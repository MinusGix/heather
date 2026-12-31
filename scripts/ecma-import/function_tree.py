"""Read ESMeta's function setters independently, including the opaque prose."""
from source import SET_NAME, SET_LENGTH
from structured import require
from tree_patterns import (Choice, assign, bit, field, guard, let, node, op, pair,
                           predicate, project, read, ref, returns, steps)


def literal(text):
    return node("StringLiteral", s=text, form=node("SyntaxLiteral"))


def prose_node(text):
    return node("YetExpression", str=text, block=None)


def delimiter(label):
    return Choice(label, tuple((literal(c), ord(c)) for c in "[](){}"))


def slot(*body):
    test = node("HasFieldCondition", ref=ref("F"), negation=False, field=[field("InitialName")],
                form=node("InternalSlot"), tyOpt=None)
    return guard(test, steps(*body))


def naming(optional):
    def check(ty):
        return node("TypeCheckCondition", expr=read("name"), negation=False, ty=[ty])

    description = read("name", "Description")
    empty = node("StringLiteral", s="", form=node("EmptyString"))
    wrapped = node("StringConcatExpression", exprs=[delimiter("left"), read("description"), delimiter("right")])
    present = guard(pair(read("description"), node("UndefinedLiteral")),
                    assign("name", empty), assign("name", wrapped))
    private = guard(check("a Private Name"), steps(assign("name", description)))
    convert = guard(check("a Symbol"), steps(let("description", description), present), private)
    convert["IfStep"]["elseConfig"]["ElseConfig"]["comma"] = False  # Else if
    first = slot(assign("F", read("name"), "InitialName"))
    space = node("HexLiteral", hex=32, hasCodeUnitDescription=True, isUnicodePrefix=False, name="SPACE")
    prefixed = node("StringConcatExpression", exprs=[read("prefix"), space, read("name")])
    note = "The choice in the following step is made independently each time this Abstract Operation is invoked."
    last = slot(node("NoteStep", note=note), node("YetStep", expr=prose_node(optional)))
    prefix = guard(predicate(read("prefix"), "Present"), steps(assign("name", prefixed), last))
    return convert, first, prefix


def pattern(rule):
    require(rule.clause in (SET_LENGTH, SET_NAME), "unknown function property")
    key = "length" if rule.clause == SET_LENGTH else "name"
    fresh = f'_F_ is an extensible object that does not have a *"{key}"* own property'
    assertion = node("AssertStep", cond=node("ExpressionCondition", expr=prose_node(fresh)))
    expected = [fresh]
    if key == "name":
        expected.append("Optionally, set _F_.[[InitialName]] to _name_.")
        middle = naming(expected[1])
        value = read("name")
    else:
        middle = ()
        value = node("ConversionExpression", op=node("ToNumber"), expr=read("length"), form=node("SyntaxLiteral"))
    fields = [[field("Value"), value]] + [[field(k), bit(k.lower())] for k in
                                         ("Writable", "Enumerable", "Configurable")]
    record = node("RecordExpression", tname="PropertyDescriptor", fields=fields, form=node("SyntaxLiteral", prefix=None))
    define = node("PerformStep", expr=op("! DefinePropertyOrThrow", read("F"), literal(key), record))
    return steps(assertion, *middle, define, returns(node("EnumLiteral", name="unused"))), expected


def read_tree(rule, body, prose):
    tree, expected = pattern(rule)
    require(prose == expected, "unexpected function setter prose")
    return project(body, tree)


def descriptor(fields, value):
    return (f"PropertyDescriptor::mk(ValueField({value}, Some({fields['writable']})), "
            f"Some({fields['enumerable']}), Some({fields['configurable']}))")


def witness(rule, body, prose):
    fields = read_tree(rule, body, prose)
    if rule.clause == SET_LENGTH:
        return f"""theorem ESMeta::arity(n: FunctionInfo::Length):
    FunctionInfo::as_number(n) =
    match n {{
        Arity(k) => SafeInteger::from_integer(OfNat(k)),
        UnboundedArity => Inf(false, ()),
    }}
{{
    Refl()
}}

theorem ESMeta::set_length<S>(ops: PropertyOps<S>, id: ℕ, n: FunctionInfo::Length, m: DefineMethod<S, Bool>):
    FunctionInfo::set_length(ops, id, n, m) =
    ops.define_property_or_throw(id, StringKey(JSString::ascii("length")),
        {descriptor(fields, "Number(FunctionInfo::as_number(n))")}, m)
{{
    Refl()
}}"""
    return f"""theorem ESMeta::spelling(d: FunctionInfo::Descriptions, n: FunctionInfo::Name):
    FunctionInfo::spelling(d, n) =
    match n {{
        PublicName(SymbolKey(i)) => match d(i) {{
            None => Some(JSString::units([])),
            Some(s) => JSString::pack([CodeUnit::literal({fields["left"]}), ..s.value] ++ [CodeUnit::literal({fields["right"]})]),
        }},
        PrivateLabel(k) => Some(k.description),
        PublicName(StringKey(s)) => Some(s),
    }}
{{
    Refl()
}}

theorem ESMeta::decorate<S>(slot: FunctionInfo::Initial<S>, raw: JSString, p: Option<JSString>, opt: Bool):
    FunctionInfo::decorate(slot, raw, p, opt) =
    match p {{
        None => Some(FunctionInfo::Label::mk(raw, FunctionInfo::write(slot, raw))),
        Some(pre) => JSString::pack(pre.value ++ [CodeUnit::literal(32), ..raw.value]).map(λ text => {{
            let first := FunctionInfo::write(slot, raw);
            let store: S → S := if opt {{ λ s => FunctionInfo::write(slot, text, first(s)) }} else {{ first }};
            FunctionInfo::Label::mk(text, store)
        }}),
    }}
{{
    Refl()
}}

theorem ESMeta::set_name<S>(
    ops: PropertyOps<S>, id: ℕ, n: FunctionInfo::Name, p: Option<JSString>, d: FunctionInfo::Descriptions,
    slot: FunctionInfo::Initial<S>, opt: Bool, m: DefineMethod<S, Bool>,
):
    FunctionInfo::set_name(ops, id, n, p, d, slot, opt, m) = {{
        let plan <- FunctionInfo::spelling(d, n).bind(λ raw => FunctionInfo::decorate(slot, raw, p, opt));
        let info := {descriptor(fields, "Str(plan.name)")};
        Some(Eval::modify(plan.update).bind(λ _ =>
            ops.define_property_or_throw(id, StringKey(JSString::ascii("name")), info, m)))
    }}
{{
    Refl()
}}"""
