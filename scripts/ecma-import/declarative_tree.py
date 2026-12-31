"""Check ESMeta's binding records, including its synthetic binding fields.

The equations below use the JSON operands, not the primary reader or
emitter. YetExpression has no structured meaning. Check its entire string
at the expected position and report it as prose.
"""
from structured import block, reference, require, unwrap, variable


def var(name):
    return {"Variable": {"name": name, "nt": None}}


def ref(base):
    return {"ReferenceExpression": {"ref": base}}


def field(base, name):
    return {"Access": {"base": base, "name": name, "kind": {"Field": {}}, "form": {"Dot": {}}}}


def returned(step):
    return unwrap(step, "ReturnStep")["expr"]


def unused(step):
    require(returned(step) == {"EnumLiteral": {"name": "unused"}}, "expected unused")


def boolean(expr):
    for bit in ("true", "false"):
        if expr == {bit.title() + "Literal": {}}:
            return bit
    raise ValueError("expected a Boolean literal")


def branch(step, test, *, otherwise=False):
    data = unwrap(step, "IfStep")
    require(data["cond"] == test and (data["elseStep"] is not None) == otherwise, "wrong guard or branch")
    return data["thenStep"], data["elseStep"]


def thrown(step):
    name = unwrap(step, "ThrowStep")["name"]
    require(name in ("ReferenceError", "TypeError"), "unexpected binding exception")
    return name


def normal(step, env, method):
    checked = unwrap(unwrap(step, "PerformStep")["expr"], "ReturnIfAbruptExpression")
    site = unwrap(checked["expr"], "InvokeMethodExpression")
    want = {"base": env, "kind": {"Component": {"hasPostfix": False}}, "name": method, "form": {"Dot": {}}}
    require(checked["check"] is False and site["tag"] == {"None": {}} and site["access"] == {"Access": want},
            f"expected ! on receiver's {method}")
    a, b = site["args"]
    return a, b


class Tree:
    def __init__(self, rule, body, prose):
        self.rule = rule
        self.prose = prose
        self.seen = []
        self.env = var(rule.receiver[1:-1])
        self.params = {formal: ref(var(actual[1:-1])) for actual, formal in rule.parameters}
        self.op = rule.header.partition(" (")[0]
        writing = self.op == "SetMutableBinding"
        self.steps = block(body, anchors=writing)
        if writing:
            rows = unwrap(unwrap(body, "BlockStep")["block"], "StepBlock")["steps"]
            anchor = {"Directive": {"name": "id", "values": ["step-setmutablebinding-missing-binding"]}}
            require([unwrap(row, "SubStep")["directive"] for row in rows] == [anchor, None, None, None],
                    "wrong missing-binding anchor")

    def has(self, missing=False):
        return {"HasBindingCondition": {"ref": self.env, "negation": missing, "binding": self.params["_N_"]}}

    def unparsed(self, step, at, *, assertion=False):
        text = self.rule.steps[at - 1].strip().removeprefix("1. ")
        if assertion:
            cond = unwrap(step, "AssertStep")["cond"]
            node = unwrap(cond, "ExpressionCondition")
            text = text.removeprefix("Assert: ").removesuffix(".")
        else:
            node = unwrap(step, "YetStep")
        require(node == {"expr": {"YetExpression": {"str": text, "block": None}}},
                f"different unparsed fragment at step {at}")
        self.seen.append(text)

    def create(self):
        let, set_outer, end = self.steps
        start = unwrap(let, "LetStep")
        local = variable(start["variable"])
        require(start["expr"] == {"RecordExpression": {
            "tname": "Declarative Environment Record", "fields": [],
            "form": {"TextWithNoElement": {"prefix": "a new", "postfix": "containing no bindings"}},
        }} and ref(var(local)) != self.params["_E_"], "expected an empty record bound to a fresh name")
        require(unwrap(set_outer, "SetStep") == {"ref": field(var(local), "OuterEnv"), "expr": self.params["_E_"]}
                and reference(returned(end)) == local, "changed outer environment or result")
        return """theorem ESMeta::new_declarative(outer: Option<ℕ>, name: JSString):
    DeclarativeEnvironment::new(outer).outer = outer ∧ DeclarativeEnvironment::new(outer).entries(name) = None
{
    ⟨Refl(), Refl()⟩
}"""

    def write(self):
        missing, force, change, end = self.steps
        nested, _ = branch(missing, self.has(True))
        check, make, init, early = block(nested)
        strict, value = self.params["_S_"], self.params["_V_"]

        def is_true(expr, negated=False):
            return {"IsAreCondition": {"left": [expr], "negation": negated, "right": [{"TrueLiteral": {}}]}}

        def checked(step):
            error, _ = branch(step, is_true(strict))
            return thrown(error)

        absent = checked(check)
        name, flag = normal(make, self.env, "CreateMutableBinding")
        require(name == self.params["_N_"] and normal(init, self.env, "InitializeBinding") == (name, value),
                "different name or value on recreation")
        deletable = boolean(flag)
        unused(early)
        binding = {"BindingLookup": {"base": self.env, "binding": name}}
        promote, _ = branch(force, is_true(ref(field(binding, "__STRICT__"))))
        assign = unwrap(promote, "SetStep")
        require(ref(assign["ref"]) == strict, "wrong strictness target")
        forced = boolean(assign["expr"])
        wait, other = branch(change, is_true(ref(field(binding, "__INITIALIZED__")), True), otherwise=True)
        error, = block(wait)
        uninitialized = thrown(error)
        mutable = {"TypeCheckCondition": {"expr": ref(binding), "negation": False, "ty": ["a Mutable Binding"]}}
        write, refuse = branch(other, mutable, otherwise=True)
        put, = block(write)
        self.unparsed(put, 10)
        fixed, fail = block(refuse)
        self.unparsed(fixed, 12, assertion=True)
        immutable = checked(fail)
        unused(end)
        return f"""theorem ESMeta::local_set(
    env: DeclarativeEnvironment, name: JSString, v: Value, strict: Bool,
    probe: Option<LocalBinding>, seen: env.entries(name) = probe,
):
    env.set_mutable_binding(name, v, strict) = match probe {{
        None => if strict {{ Err({absent}) }} else {{
            let mode := Mutable({deletable});
            let reserved := env.replace_entry(name, Some(LocalBinding::mk(mode, None)));
            Ok(reserved.replace_entry(name, Some(LocalBinding::mk(mode, Some(v)))))
        }},
        Some(cell) => match cell.value {{
            None => Err({uninitialized}),
            Some(_) => match cell.mode {{
                Mutable(_) => Ok(env.replace_entry(name, Some(LocalBinding::mk(cell.mode, Some(v))))),
                Immutable(_) => if (if cell.mode.strict() {{ {forced} }} else {{ strict }}) {{
                    Err({immutable})
                }} else {{ Ok(env) }},
            }},
        }},
    }}
{{
    rw(DeclarativeEnvironment::set_mutable_binding, env.observed(name, probe, seen));
    match probe generalizing (seen) {{ None => Refl(), Some(_) => Refl() }}
}}"""

    def equation(self):
        op = self.op
        if op == "NewDeclarativeEnvironment":
            return self.create()
        if op == "SetMutableBinding":
            return self.write()
        if op in ("HasThisBinding", "HasSuperBinding", "WithBaseObject"):
            step, = self.steps
            expr = returned(step)
            if op == "WithBaseObject":
                require(expr == {"UndefinedLiteral": {}}, "expected undefined")
                target, answer = "with_base_object", "Undefined"
            else:
                target = "has_this_binding" if op == "HasThisBinding" else "has_super_binding"
                answer = boolean(expr)
            return (f"theorem ESMeta::local_{target}(env: DeclarativeEnvironment): "
                    f"env.{target}() = {answer} {{ Refl() }}")
        if op == "HasBinding":
            test, end = self.steps
            found, _ = branch(test, self.has())
            a, b = boolean(returned(found)), boolean(returned(end))
            return f"""theorem ESMeta::local_has(env: DeclarativeEnvironment, name: JSString):
    env.has_binding(name) = if env.entries(name).is_some() {{ {a} }} else {{ {b} }}
{{
    rw(DeclarativeEnvironment::has_binding);
    match env.entries(name) {{ None => Refl(), Some(_) => Refl() }}
}}"""
        if op == "InitializeBinding":
            waiting, set_value, record, end = self.steps
            self.unparsed(waiting, 1, assertion=True)
            self.unparsed(set_value, 2)
            self.unparsed(record, 3)
            unused(end)
            return """theorem ESMeta::local_init(
    env: DeclarativeEnvironment, name: JSString, mode: BindingMode, v: Value,
    hit: env.entries(name) = Some(LocalBinding::mk(mode, None)),
): env.initialize_binding(name, v, mode, hit).entries(name) = Some(LocalBinding::mk(mode, Some(v))) {
    env.stored(name, _)
}"""
        first, *rest = self.steps
        create = op in ("CreateMutableBinding", "CreateImmutableBinding")
        require(unwrap(first, "AssertStep")["cond"] == self.has(create), "unexpected binding premise")
        if create:
            make, end = rest
            self.unparsed(make, 2)
            unused(end)
            mode = "Mutable" if op == "CreateMutableBinding" else "Immutable"
            return f"""theorem ESMeta::local_{mode.lower()}(
    env: DeclarativeEnvironment, name: JSString, flag: Bool, none: env.entries(name) = None,
): env.create_{mode.lower()}_binding(name, flag, none).entries(name) = Some(LocalBinding::mk({mode}(flag), None)) {{
    env.stored(name, _)
}}"""
        if op == "GetBindingValue":
            check, get = rest
            self.unparsed(check, 2)
            self.unparsed(get, 3)
            return """theorem ESMeta::local_read(
    env: DeclarativeEnvironment, name: JSString, strict: Bool, b: LocalBinding, hit: env.entries(name) = Some(b),
): env.get_binding_value(name, strict, b, hit) =
        match b.value { Some(v) => Ok(v), None => Err(ReferenceError) }
{
    Refl()
}"""
        require(op == "DeleteBinding", "unexpected binding method")
        test, remove, end = rest
        self.unparsed(test, 2)
        self.unparsed(remove, 3)
        removed = boolean(returned(end))
        return f"""theorem ESMeta::local_delete(
    env: DeclarativeEnvironment, name: JSString, b: LocalBinding, hit: env.entries(name) = Some(b),
): env.delete_binding(name, b, hit) =
        if b.mode.deletable() {{ ({removed}, env.replace_entry(name, None)) }} else {{ (false, env) }}
{{
    rw(DeclarativeEnvironment::delete_binding);
    match b.mode.deletable() {{ false => Refl(), true => Refl() }}
}}"""


def witness(rule, body, prose):
    tree = Tree(rule, body, prose)
    result = tree.equation()
    require(tree.seen == tree.prose, "unexpected unparsed binding steps")
    return result
