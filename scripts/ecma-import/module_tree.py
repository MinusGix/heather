"""Independent ESMeta patterns for the 2026 Module Environment Record."""
from source import CREATE_IMPORT, MODULE_VALUE
from structured import require
import tree_patterns as t

READ = [
    "the binding for _N_ is an indirect binding",
    "Let _M_ and _N2_ be the indirection values provided when this binding for _N_ was created.",
    "If the binding for _N_ in _envRec_ is an uninitialized binding, throw a *ReferenceError* exception.",
    "Return the value currently bound to _N_ in _envRec_.",
]
CREATE = [
    "When _M_.[[Environment]] is instantiated, it will have a direct binding for _N2_",
    "Create an immutable indirect binding in _envRec_ for _N_ that references _M_ and _N2_ as its target binding "
    "and record that the binding is initialized.",
]


def lookup():
    indirect = t.node("ExpressionCondition", expr=t.node("YetExpression", str=READ[0], block=None))
    empty = t.pair(t.read("targetEnv"), t.node("EnumLiteral", name="empty"))
    access = t.node("Access", base=t.variable("targetEnv"), name="GetBindingValue",
                    kind=t.node("Component", hasPostfix=False), form=t.node("Dot"))
    call = t.node("InvokeMethodExpression", access=access, args=[t.read("N2"), t.TRUE],
                  tag=t.node("AfterCall", c="effects"))
    missing = t.Choice("missing", (("ReferenceError", "ReferenceError"), ("TypeError", "TypeError")))
    chase = t.steps(t.prose(READ[1]), t.let("targetEnv", t.read("M", "Environment")),
                    t.guard(empty, t.node("ThrowStep", name=missing)), t.returns(t.abrupt("?", call)))
    return t.steps(t.assertion(t.pair(t.read("S"), t.TRUE)), t.assertion(t.has_binding("envRec", "N")),
                   t.guard(indirect, chase), t.prose(READ[2]), t.prose(READ[3]))


def create():
    return t.steps(t.assertion(t.has_binding("envRec", "N", True)), t.prose(CREATE[0], True), t.prose(CREATE[1]),
                   t.returns(t.node("EnumLiteral", name="unused")))


def witness(rule, body, prose):
    if rule.clause == MODULE_VALUE:
        require(prose == READ, "unrecognized binding read prose")
        missing = t.project(body, lookup())["missing"]
        return f"""theorem tree_module_get<A>(
    table: Module::Table<A>, n: ℕ, env: Module::Environment<A>, key: JSString,
): Module::get_binding_value(table, Succ(n), env, key, true) =
    match env.imports(key) {{
        None => match env.local.entries(key) {{
            Some(b) => Answer(match b.value {{
                None => Err(ReferenceError),
                Some(v) => Ok(v),
            }}),
            None => Outside,
        }},
        Some(link) => match env.local.entries(key) {{
            None => match table(link.module_id) {{
                Some(e) => Module::get_binding_value(table, n, e, link.name, true),
                None => Answer(Err({missing})),
            }},
            Some(_) => Outside,
        }},
    }}
{{ Refl() }}

theorem tree_module_strict<A>(table: Module::Table<A>, n: ℕ, env: Module::Environment<A>, key: JSString):
    Module::get_binding_value(table, Succ(n), env, key, false) = Outside
{{ Refl() }}"""
    if rule.clause == CREATE_IMPORT:
        require(prose == CREATE, "unrecognized import binding prose")
        t.project(body, create())
        return """theorem tree_create_import<A, S>(
    e: Module::Environment<A>, x, y, z: JSString, id: ℕ, tables: S → Module::Table<A>,
    free: Module::Vacant(e, x), ok: Module::DirectWhenReady(tables, id, y),
): Module::create_import_binding(e, x, id, y, tables, free, ok).imports(z) =
    if z == x { Some(Module::Indirection::mk(id, y)) } else { e.imports(z) }
{ Refl() }"""
    require(not prose, "unrecognized this binding prose")
    if rule.name == "ModuleEnvironmentRecord.HasThisBinding":
        result = t.project(body, t.steps(t.returns(t.bit("this"))))
        return f"""theorem tree_module_has_this<A>(e: Module::Environment<A>): Module::has_this_binding(e) = {result["this"]}
{{ Refl() }}"""
    require(rule.name == "ModuleEnvironmentRecord.GetThisBinding", "unrecognized Module Environment method")
    t.project(body, t.steps(t.returns(t.node("UndefinedLiteral"))))
    return """theorem tree_module_get_this<A>(e: Module::Environment<A>): Module::get_this_binding(e) = Undefined
{ Refl() }"""
