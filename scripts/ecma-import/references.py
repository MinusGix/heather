"""Lower the Reference Record algorithms to case analysis and suspended reads.

Branches on record kinds refine the type of the base and name. Only the
public-property path can replace [[ReferencedName]]. Check this control
flow before lowering it and retain the changed name in the read result.
"""
import re

from source import PARAMETER, parse


KINDS = ("Unresolvable(_, _, _)", "Binding(_, _, _)", "Public(_)", "Private(_)")
TESTS = {"[[Base]] is ~unresolvable~": {0}, "[[Base]] is an Environment Record": {1},
         "[[ReferencedName]] is a Private Name": {3}}
PREDICATES = {"IsPropertyReference": "is_property", "IsUnresolvableReference": "is_unresolvable",
              "IsPrivateReference": "is_private", "IsSuperReference": "is_super"}
BITS = {"*true*": "true", "*false*": "false"}
META = '<emu-meta effects="user-code">'
ENV_LINK = ' (see <emu-xref href="#sec-environment-records"></emu-xref>)'
COMPUTED = "EvaluatePropertyAccessWithExpressionKey"
NAMED = "EvaluatePropertyAccessWithIdentifierKey"
DELAY = ("NOTE: In most cases, ToPropertyKey will be performed on {value} immediately after this step. "
         "However, in the case of `a[b] = c`, it will not be performed until after evaluation of `c`.")


def bit(value):
    if value not in BITS:
        raise ValueError(f"expected a Boolean, got {value}")
    return BITS[value]


def one_return(steps):
    if len(steps) != 1 or steps[0].branch or not steps[0].text.startswith("Return "):
        raise ValueError("expected a single return")
    return steps[0].text.removeprefix("Return ")


def predicate(rule):
    """Evaluate guards on the disjoint record cases, in source order."""
    body = parse(rule.bind_parameters())
    if rule.name == "IsSuperReference":
        first, last = body
        if first.text not in ("_V_.[[ThisValue]] is ~empty~", "_V_.[[ThisValue]] is not ~empty~"):
            raise ValueError("expected a test for an absent receiver")
        empty, present = bit(one_return(first.branch)), bit(one_return([last]))
        if " is not " in first.text:
            empty, present = present, empty
        # Only a property base can have a super receiver.
        check = ("match field.this_value {\n" + f"            None => {empty},\n"
                 + f"            Some(_) => {present},\n" + "        }")
        results = [empty, empty, check, check]
        kinds = (*KINDS[:2], "Public(field)", "Private(field)")
    else:
        kinds = KINDS
        results = [bit(one_return(body[-1:]))] * len(kinds)
        for step in reversed(body[:-1]):
            test = step.text.removeprefix("_V_.")
            if test not in TESTS or test == step.text:
                raise ValueError(f"step {step.number}: unknown Reference Record test")
            answer = bit(one_return(step.branch))
            for i in TESTS[test]:
                results[i] = answer
    arms = "\n".join(f"        {kind} => {value}," for kind, value in zip(kinds, results, strict=True))
    return f"""fn RefRecord::{PREDICATES[rule.name]}<S, N>(ref: RefRecord<S, N>) → Bool {{
    match ref {{
{arms}
    }}
}}"""


def this_value(rule):
    assertion, guard, other = parse(rule.bind_parameters())
    if (assertion.text != "Assert: IsPropertyReference(_V_) is *true*" or assertion.branch
            or guard.text != "IsSuperReference(_V_) is *true*" or one_return(guard.branch) != "_V_.[[ThisValue]]"
            or one_return([other]) != "_V_.[[Base]]"):
        raise ValueError("expected the property precondition and the super receiver or base")
    return """fn Property::get_this_value<N>(ref: Property<N>) → Value {
    match ref.this_value {
        Some(receiver) => receiver,
        None => ref.base,
    }
}"""


class Reader:
    """Bind parameters by position and locals at their exact Let step."""

    def __init__(self, rule):
        self.names = {formal: actual for actual, formal in rule.parameters}
        self.bound = set(self.names.values())
        if rule.receiver:
            self.bound.add(rule.receiver)
        self.lines = rule.steps
        self.index = 0

    def take(self, depth=0):
        self.index += 1
        if self.index > len(self.lines):
            raise ValueError(f"missing step {self.index}")
        prefix = "  " * depth + "1. "
        line = self.lines[self.index - 1]
        if not line.startswith(prefix):
            raise ValueError(f"step {self.index}: expected a step at depth {depth}")
        return line.removeprefix(prefix)

    def match(self, pattern, depth=0):
        line = self.take(depth)
        result = re.fullmatch(pattern, line)
        if not result:
            raise ValueError(f"step {self.index}: unexpected step {line!r}")
        return result.groups()

    def expect(self, text, depth=0):
        self.match(re.escape(text), depth)

    def bind(self, expr, depth=0, *, anchor=None):
        prefix = f'[id="{anchor}"] ' if anchor else ""
        return self.bind_between(prefix + "Let ", " be " + expr + ".", depth)

    def bind_between(self, before, after, depth=0):
        name, = self.match(re.escape(before) + "(" + PARAMETER.pattern + ")" + re.escape(after), depth)
        if name in self.bound:
            raise ValueError(f"step {self.index}: duplicate binding {name}")
        self.bound.add(name)
        return name

    def method(self, target, method, args, depth, *, bind=False, environment=False, perform=False):
        name = target + "." + method
        params = "(" + ", ".join(args) + ")"
        # Before 2026 the effect tag ended before the argument list.
        forms = [META + name + params + "</emu-meta>", META + name + "</emu-meta>" + params]
        forms = "(?:" + "|".join(map(re.escape, forms)) + ")"
        suffix = (ENV_LINK if environment else "") + "."
        prefix = "Let (" + PARAMETER.pattern + r") be \? " if bind else r"Perform \? " if perform else r"Return \? "
        names = self.match(prefix + forms + re.escape(suffix), depth)
        if bind:
            if names[0] in self.bound:
                raise ValueError(f"step {self.index}: duplicate binding {names[0]}")
            self.bound.add(names[0])
            return names[0]

    def finish(self):
        if self.index != len(self.lines):
            raise ValueError(f"step {self.index + 1}: unconsumed steps")

    def property_key(self, name):
        self.expect(f"If {name} is not a property key, then", 1)
        self.expect(f"Set {name} to ? ToPropertyKey({name}).", 2)
        return """            let key <- match ref.name {
                Key(k) => Eval::pure(k),
                Pending(convert) => convert,
            };"""

    def environment(self, base, method, args, *, link):
        # After a terminal return, the explicit else in 2025 is redundant.
        depth = 0
        if self.lines[self.index:self.index + 1] == ("1. Else,",):
            self.expect("Else,")
            depth = 1
        env = self.bind(base, depth)
        self.expect(f"Assert: {env} is an Environment Record.", depth)
        self.method(env, method, args, depth, environment=link)


def guard(reader, success, strict, depth, *, return_status=False):
    ok, mode, error = reader.match(
        "If " + re.escape(success) + r" is (\*\w+\*) and " + re.escape(strict)
        + r" is (\*\w+\*), throw a \*(TypeError|ReferenceError)\* exception\.", depth)
    reader.expect("Return " + (success if return_status else "~unused~") + ".", depth)
    return ("! " if bit(ok) == "false" else "") + "success && " + ("! " if bit(mode) == "false" else "") + "strict", error


def get_or_set(reader, write):
    obj, key = reader.names["_O_"], reader.names["_P_"]
    if not write:
        reader.method(obj, "[[Get]]", [key, obj], 0)
        return """fn PropertyOps::get_object<S>(ops: PropertyOps<S>, obj: ℕ, key: PropertyKey) → Eval<S, Value> {
    ops.get(obj, key, Object(obj))
}"""
    status = reader.method(obj, "[[Set]]", [key, reader.names["_V_"], obj], 0, bind=True)
    test, error = guard(reader, status, reader.names["_Throw_"], 0)
    return f"""fn PropertyOps::set_object<S>(ops: PropertyOps<S>, obj: ℕ, key: PropertyKey, v: Value, strict: Bool) → Eval<S, Unit> {{
    let success <- ops.set(obj, key, v, Object(obj));
    if {test} {{ ops.error({error}) }} else {{ Eval::pure(()) }}
}}"""


def member(reader, computed):
    p = reader.names
    if computed:
        ref = reader.bind("? Evaluation of " + p["_expression_"])
        value = reader.bind(f"? GetValue({ref})")
        reader.expect(DELAY.format(value=value))
    else:
        value = reader.bind("the StringValue of " + p["_identifierName_"])
    reader.expect("Return the Reference Record { [[Base]]: " + p["_baseValue_"] + ", [[ReferencedName]]: " + value
                  + ", [[Strict]]: " + p["_strict_"] + ", [[ThisValue]]: ~empty~ }.")
    if computed:
        return """fn RefRecord::computed<S>(
    base: Value,
    expression: Operand<S>,
    strict: Bool,
    convert: Value → Eval<S, PropertyKey>,
) → Eval<S, RefRecord<S, PropertyName<S>>> {
    let reference <- expression;
    let value <- reference.get_value();
    Eval::pure(Public(Property::mk(base, PropertyName::of_value(value, convert), strict, None)))
}"""
    return """fn RefRecord::named<S>(base: Value, name: JSString, strict: Bool) → RefRecord<S, PropertyName<S>> {
    Public(Property::mk(base, Key(StringKey(name)), strict, None))
}"""


def other_cases(reader, write):
    v = reader.names["_V_"]
    strict, name = v + ".[[Strict]]", v + ".[[ReferencedName]]"
    if write:
        w = reader.names["_W_"]
        reader.expect(f"If {v} is not a Reference Record, throw a *ReferenceError* exception.")
        reader.expect(f"If IsUnresolvableReference({v}) is *true*, then")
        mode, error = reader.match("If " + re.escape(strict) + r" is (\*\w+\*), throw a \*(\w+)\* exception\.", 1)
        if error not in ("ReferenceError", "TypeError"):
            raise ValueError("unsupported error kind")
        global_obj = reader.bind("GetGlobalObject()", 1)
        throw, = reader.match(re.escape(f"Perform ? Set({global_obj}, {name}, {w}, ") + r"(\*\w+\*)\)\.", 1)
        reader.expect("Return ~unused~.", 1)
        cond = "strict" if bit(mode) == "true" else "! strict"
        return f"""        Immediate(_) => ops.error(ReferenceError),
        Located(Unresolvable(global, name, strict)) => if {cond} {{
            ops.error({error})
        }} else {{
            Eval::mk(λ s => ops.set_object(global(s), StringKey(name), v, {bit(throw)}).run(s))
        }},"""
    reader.expect(f"If {v} is not a Reference Record, return {v}.")
    reader.expect(f"If IsUnresolvableReference({v}) is *true*, throw a *ReferenceError* exception.")
    return """        Immediate(v) => Eval::pure(ReadBack::mk(v, Immediate(v))),
        Located(Unresolvable(_, _, _)) => ops.error(ReferenceError),"""


def put_or_get(reader, write):
    v = reader.names["_V_"]
    w = [reader.names["_W_"]] if write else []
    base, name, strict = (v + ".[[" + field + "]]" for field in ("Base", "ReferencedName", "Strict"))
    initial = other_cases(reader, write)
    reader.expect(f"If IsPropertyReference({v}) is *true*, then")
    anchor = "step-putvalue-toobject" if write else "step-getvalue-toobject"
    obj = reader.bind(f"? ToObject({base})", 1, anchor=anchor)
    reader.expect(f"If IsPrivateReference({v}) is *true*, then", 1)
    op = "PrivateSet" if write else "PrivateGet"
    reader.expect("Return ? " + op + "(" + ", ".join([obj, name, *w]) + ").", 2)

    resolve = reader.property_key(name)
    args = [name, *w, f"GetThisValue({v})"]
    status = reader.method(obj, "[[Set]]" if write else "[[Get]]", args, 1, bind=write)
    if write:
        test, error = guard(reader, status, strict, 1)

    reader.environment(base, "SetMutableBinding" if write else "GetBindingValue", [name, *w, strict], link=True)

    # The same name update occurs in both algorithms. The get path returns
    # that name as part of the result for subsequent use by assignments.
    if write:
        return f"""fn PropertyOps::put_value<S>(ops: PropertyOps<S>, target: Target<S, PropertyName<S>>, v: Value) → Eval<S, Unit> {{
    match target {{
{initial}
        Located(Private(ref)) => {{
            let obj <- ops.to_object(ref.base);
            ref.name.set(obj, v)
        }},
        Located(Public(ref)) => {{
            let obj <- ops.to_object(ref.base);
{resolve}
            let success <- ops.set(obj, key, v, ref.get_this_value());
            let strict := ref.strict;
            if {test} {{ ops.error({error}) }} else {{ Eval::pure(()) }}
        }},
        Located(Binding(env, name, strict)) => env.set_mutable_binding(name, v, strict),
    }}
}}"""
    return f"""fn PropertyOps::get_value<S>(
    ops: PropertyOps<S>,
    target: Target<S, PropertyName<S>>,
) → Eval<S, ReadBack<Target<S, PropertyKey>>> {{
    match target {{
{initial}
        Located(Private(ref)) => {{
            let obj <- ops.to_object(ref.base);
            let v <- ref.name.get(obj);
            Eval::pure(ReadBack::mk(v, Located(Private(ref))))
        }},
        Located(Public(ref)) => {{
            let obj <- ops.to_object(ref.base);
{resolve}
            let v <- ops.get(obj, key, ref.get_this_value());
            Eval::pure(ReadBack::mk(v, Located(Public(ref.rename(key)))))
        }},
        Located(Binding(env, name, strict)) => {{
            let v <- env.get_binding_value(name, strict);
            Eval::pure(ReadBack::mk(v, Located(Binding(env, name, strict))))
        }},
    }}
}}"""


def reference(rule):
    if rule.name in PREDICATES:
        return predicate(rule)
    if rule.name == "GetThisValue":
        return this_value(rule)
    reader = Reader(rule)
    if rule.name in (COMPUTED, NAMED):
        code = member(reader, rule.name == COMPUTED)
    elif rule.name == "HasProperty":
        reader.method(reader.names["_O_"], "[[HasProperty]]", [reader.names["_P_"]], 0)
        code = """fn PropertyOps::has_property<S>(ops: PropertyOps<S>, obj: ℕ, key: PropertyKey) → Eval<S, Bool> {
    ops.has(obj, key)
}"""
    elif rule.name in ("Get", "Set"):
        code = get_or_set(reader, rule.name == "Set")
    elif rule.name in ("GetValue", "PutValue"):
        code = put_or_get(reader, rule.name == "PutValue")
    else:
        raise ValueError(f"unsupported reference rule {rule.name}")
    reader.finish()
    return code


def delete(rule):
    """Only references that can survive delete's early errors are inhabitants."""
    r = Reader(rule)
    ref = r.bind("? Evaluation of |UnaryExpression|")
    base, name, strict = (ref + ".[[" + field + "]]" for field in ("Base", "ReferencedName", "Strict"))
    direct, = r.match(re.escape(f"If {ref} is not a Reference Record, return ") + r"(\*\w+\*)\.")
    r.expect(f"If IsUnresolvableReference({ref}) is *true*, then")
    r.expect(f"Assert: {strict} is *false*.", 1)
    missing, = r.match(r"Return (\*\w+\*)\.", 1)
    r.expect(f"If IsPropertyReference({ref}) is *true*, then")
    r.expect(f"Assert: IsPrivateReference({ref}) is *false*.", 1)
    super_error, = r.match(re.escape(f"If IsSuperReference({ref}) is *true*, throw a ")
                           + r"\*(TypeError|ReferenceError)\* exception\.", 1)
    obj = r.bind(f"? ToObject({base})", 1, anchor="step-delete-operator-toobject")
    resolve = r.property_key(name)
    status = r.method(obj, "[[Delete]]", [name], 1, bind=True)
    test, error = guard(r, status, strict, 1, return_status=True)
    r.environment(base, "DeleteBinding", [name], link=False)
    r.finish()
    return f"""fn PropertyOps::delete<S>(
    ops: PropertyOps<S>,
    remove: Deletion<S>,
    operand: Eval<S, DeleteTarget<S>>,
) → Eval<S, Bool> {{
    let target <- operand;
    match target {{
        NonReference(_) => Eval::pure({bit(direct)}),
        MissingName(_) => Eval::pure({bit(missing)}),
        Member(ref) => {{
            if let Some(_) := ref.this_value {{
                return ops.error({super_error});
            }}
            let obj <- ops.to_object(ref.base);
{resolve}
            let success <- remove(obj, key);
            let strict := ref.strict;
            if {test} {{ ops.error({error}) }} else {{ Eval::pure(success) }}
        }},
        ScopedName(env, name) => env.delete_binding(name),
    }}
}}"""
