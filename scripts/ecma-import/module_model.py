"""Read the Module Environment methods and CreateImportBinding.

The import names a module and a key. It cannot carry a copy of a value.
The assertion about a future instantiation becomes a proof parameter.
"""
from dataclasses import dataclass
import re

from declarative import exception
from references import META, Reader
from source import CREATE_IMPORT, MODULE_VALUE, PARAMETER


@dataclass(frozen=True)
class Lookup:
    module: str
    target: str
    environment: str
    absent: str
    pending: str

    @property
    def before(self):
        # The unwrapped target is available after the empty check.
        return {5: {self.module: "Module", self.target: "String"}, 7: {self.environment: "ModuleEnvironment"}}


def lookup(r, env):
    name = r.names["_N_"]
    r.expect(f'Assert: {r.names["_S_"]} is *true*.')
    r.expect(f"Assert: {env} has a binding for {name}.")
    r.expect(f"If the binding for {name} is an indirect binding, then")
    var = "(" + PARAMETER.pattern + ")"
    suffix = f" be the indirection values provided when this binding for {name} was created."
    module, target = r.match(f"Let {var} and {var}" + re.escape(suffix), 1)
    if module == target or r.bound.intersection((module, target)):
        raise ValueError("duplicate indirection binding")
    r.bound.update((module, target))
    record = r.bind(f"{module}.[[Environment]]", 1)
    absent = exception(r, f"If {record} is ~empty~, throw ", 1)
    # In 2025 the effect annotation covers the name, in 2026 the
    # entire call. The draft removed it. Keep the ? in all three.
    call = record + ".GetBindingValue"
    args = f"({target}, *true*)"
    forms = (META + call + "</emu-meta>" + args, META + call + args + "</emu-meta>", call + args)
    r.match(r"Return \? (?:" + "|".join(map(re.escape, forms)) + r")\.", 1)
    pending = exception(r, f"If the binding for {name} in {env} is an uninitialized binding, throw ")
    r.expect(f"Return the value currently bound to {name} in {env}.")
    return Lookup(module, target, record, absent, pending)


def read(rule):
    r = Reader(rule)
    plan = None
    if rule.clause == CREATE_IMPORT:
        env, name, module, target = (r.names[k] for k in ("_envRec_", "_N_", "_M_", "_N2_"))
        r.expect(f"Assert: {env} does not already have a binding for {name}.")
        r.expect(f"Assert: When {module}.[[Environment]] is instantiated, it will have a direct binding for {target}.")
        r.expect(f"Create an immutable indirect binding in {env} for {name} that references {module} and {target} "
                 "as its target binding and record that the binding is initialized.")
        r.expect("Return ~unused~.")
    elif rule.clause == MODULE_VALUE:
        plan = lookup(r, rule.receiver)
    elif rule.name == "ModuleEnvironmentRecord.HasThisBinding":
        r.expect("Return *true*.")
    elif rule.name == "ModuleEnvironmentRecord.GetThisBinding":
        r.expect("Return *undefined*.")
    else:
        raise ValueError(f"unknown module operation {rule.label}")
    r.finish()
    return plan


def emit(rule):
    p = read(rule)
    if rule.clause == CREATE_IMPORT:
        return """fn Module::create_import_binding<A, S>(
    env: Module::Environment<A>,
    name: JSString,
    id: ℕ,
    target: JSString,
    tables: S → Module::Table<A>,
    vacant: Module::Vacant(env, name),
    ready: Module::DirectWhenReady(tables, id, target),
) → Module::Environment<A> {
    env with {
        imports = λ key => if key == name { Some(Module::Indirection::mk(id, target)) } else { env.imports(key) },
    }
}"""
    if p:
        return f"""fn Module::get_binding_value<A>(table: Module::Table<A>, depth: ℕ) → Module::Getter<A> {{
    Module::follow(
        λ next env name strict => {{
            if strict {{
                match env.imports(name) {{
                    Some(link) => match env.local.entries(name) {{
                        Some(_) => Outside,
                        None => match table(link.module_id) {{
                            None => Answer(Err({p.absent})),
                            Some(target) => next(target, link.name, true),
                        }},
                    }},
                    None => match env.local.entries(name) {{
                        None => Outside,
                        Some(cell) => Answer(match cell.value {{
                            None => Err({p.pending}),
                            Some(v) => Ok(v),
                        }}),
                    }},
                }}
            }} else {{
                Outside
            }}
        }},
        depth,
    )
}}"""
    if rule.name.endswith(".HasThisBinding"):
        return "fn Module::has_this_binding<A>(env: Module::Environment<A>) → Bool { true }"
    return "fn Module::get_this_binding<A>(env: Module::Environment<A>) → Value { Undefined }"
