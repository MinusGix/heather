"""Read the MakeConstructor tree independently, including both links."""
from function_tree import literal, prose_node
from structured import require
from tree_patterns import (Choice, assign, bit, field, guard, node, op, pair,
                           predicate, project, read, returns, steps)


def construct(label):
    def definition(kind):
        return node("XRefExpression", kind=node("Definition"),
                    id=f"sec-{kind}-function-objects-construct-argumentslist-newtarget")

    return Choice(label, ((definition("ecmascript"), "ECMAScriptConstruct"),
                          (definition("built-in"), "BuiltinConstruct")))


def write(target, name, value, writable):
    fields = [[field("Value"), read(value)], [field("Writable"), read(writable)],
              [field("Enumerable"), bit(name + "_enumerable")],
              [field("Configurable"), bit(name + "_configurable")]]
    record = node("RecordExpression", tname="PropertyDescriptor", fields=fields, form=node("SyntaxLiteral", prefix=None))
    return node("PerformStep", expr=op("! DefinePropertyOrThrow", read(target), literal(name), record))


def pattern(rule):
    f, w, p = (s[1:-1] for s, _ in rule.parameters)
    test = node("TypeCheckCondition", expr=read(f), negation=False, ty=["an E C M A Script Function Object"])
    assertion = node("AssertStep", cond=pair(op("IsConstructor", read(f)), bit("prior")))
    text = f'_{f}_ is an extensible object that does not have a *"prototype"* own property'
    fresh = node("AssertStep", cond=node("ExpressionCondition", expr=prose_node(text)))
    install = guard(test, steps(assertion, fresh, assign(f, construct("ordinary"), "Construct")),
                    steps(assign(f, construct("builtin"), "Construct")))
    kind = Choice("kind", ((node("EnumLiteral", name="base"), "BaseConstructor"),
                           (node("EnumLiteral", name="derived"), "DerivedConstructor")))
    writable = guard(predicate(read(w), "Present", True), assign(w, bit("default")))
    base = node("IntrinsicExpression", intr=node("Intrinsic", base="Object", props=["prototype"]))
    init = assign(p, op("OrdinaryObjectCreate", base))
    owned = guard(predicate(read(p), "Present", True), steps(init, write(p, "constructor", f, w)))
    return steps(install, assign(f, kind, "ConstructorKind"), writable, owned,
                 write(f, "prototype", p, w), returns(node("EnumLiteral", name="unused"))), text


def witness(rule, body, prose):
    expected, text = pattern(rule)
    require(prose == [text], "wrong unparsed prototype assertion")
    data = project(body, expected)
    return f"""namespace Promotion {{
    theorem esmeta_premises(t: Target):
        Premises(t) = match t.method {{
            ECMAScriptCall => (Value::Object(t.id).is_constructor(λ _ => t.construct.is_some()) = {data['prior']})
                ∧ t.extensible = true ∧ t.existing = None,
            BuiltinCall => Unit,
        }}
    {{ Refl() }}

    fn from_tree(t: Target, flag: Option<Bool>, p: Option<ℕ>, next, base: ℕ) → Change {{
        let method: Closure::Construct := match t.method {{
            ECMAScriptCall => {data['ordinary']},
            BuiltinCall => {data['builtin']},
        }};
        let w := match flag {{ Some(x) => x, None => {data['default']}, }};
        let back := Closure::Property::mk(StringKey(JSString::ascii("constructor")),
            DataProperty(Object(t.id), w, {data['constructor_enumerable']}, {data['constructor_configurable']}));
        let chosen := match p {{ Some(i) => i, None => next, }};
        let body := match p {{
            Some(_) => None,
            None => Some(Allocation::mk(next, CreationHeap::ready(Some(base), []), back)),
        }};
        let exposed := Closure::Property::mk(StringKey(JSString::ascii("prototype")),
            DataProperty(Object(chosen), w, {data['prototype_enumerable']}, {data['prototype_configurable']}));
        Change::mk(t.id, method, {data['kind']}, body, exposed)
    }}

    theorem esmeta_promotion(t: Target, w: Option<Bool>, p: Option<ℕ>, next, base: ℕ, h: Premises(t)):
        make(t, w, p, next, base, h) = from_tree(t, w, p, next, base)
    {{
        match p {{ _ => match w {{ _ => Refl(), }}, }}
    }}
}}"""
