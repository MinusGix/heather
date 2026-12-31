"""Read OrdinaryFunctionCreate and the active script search.

Follow the assignments to the same allocated object. The two calls that
can write storage lower to the fresh allocation snapshot and the public
length definition. closure_publish.hthr connects both to their generated
effectful algorithms.
"""
from dataclasses import dataclass
import re

import closure_schema as schema
from declarative import boolean
from references import Reader, bit
from source import FUNCTION_TABLE

CALL = "sec-ecmascript-function-objects-call-thisargument-argumentslist"
MODES = {"lexical": "LexicalThis", "strict": "StrictThis", "global": "GlobalThis"}
RESULTS = {"OrdinaryObjectCreate": "Object", "IsStrict": "Boolean", "GetActiveScriptOrModule": "Script|Module|Null",
           "ExpectedArgumentCount": "Index", "SetFunctionLength": "Unused"}


def active(rule, *, earlier=False):
    r = Reader(rule)
    r.expect("If the execution context stack is empty, return *null*.")
    ec = r.bind("the topmost execution context on the execution context stack whose ScriptOrModule component is not *null*")
    empty = "If no such execution context exists, return *null*."
    field = f"{ec}'s ScriptOrModule."
    if earlier:
        r.expect(empty + " Otherwise, return " + field)
    else:
        r.expect(empty)
        r.expect("Return " + field)
    r.finish()
    return """fn Closure::active(stack: List<Option<Closure::Owner>>) → Option<Closure::Owner> {
    match stack {
        [] => None,
        [None, .._] with (older) => older,
        [Some(owner), .._] => Some(owner),
    }
}"""


@dataclass(frozen=True)
class Plan:
    layout: schema.Layout
    lexical: bool
    strict: str
    first: str
    second: str
    third: str
    is_class: str
    after: dict


def read(rule):
    if rule.layout is None:
        raise ValueError("missing function slot table")
    r = Reader(rule)
    n = r.names
    slots = r.bind(f'the internal slots listed in <emu-xref href="#{FUNCTION_TABLE}"></emu-xref>')
    obj = r.bind(f"OrdinaryObjectCreate({n['_functionPrototype_']}, {slots})")

    def write(key, value):
        r.expect(f"Set {obj}.[[{key}]] to {value}.")

    write("Call", f'the definition specified in <emu-xref href="#{CALL}"></emu-xref>')
    write("SourceText", n["_sourceText_"])
    write("FormalParameters", n["_ParameterList_"])
    write("ECMAScriptCode", n["_Body_"])
    strict = r.bind(f"IsStrict({n['_Body_']})")
    write("Strict", strict)
    assign = re.escape(f", set {obj}.[[ThisMode]] to ") + r"~(lexical|strict|global)~\."
    kind, first = r.match(re.escape(f"If {n['_thisMode_']} is ") + r"~(lexical-this|non-lexical-this)~" + assign)
    test, second = r.match(re.escape(f"Else if {strict} is ") + r"(\*(?:true|false)\*)" + assign)
    third, = r.match("Else" + assign)
    flag = boolean(r, f"Set {obj}.[[IsClassConstructor]] to ")
    write("Environment", n["_env_"])
    write("PrivateEnvironment", n["_privateEnv_"])
    write("ScriptOrModule", "GetActiveScriptOrModule()")
    write("Realm", "the current Realm Record")
    write("HomeObject", "*undefined*")
    write("Fields", "a new empty List")
    write("PrivateMethods", "a new empty List")
    write("ClassFieldInitializerName", "~empty~")
    count = r.bind(f"the ExpectedArgumentCount of {n['_ParameterList_']}")
    r.expect(f"Perform SetFunctionLength({obj}, {count}).")
    r.expect(f"Return {obj}.")
    r.finish()
    after = {1: {slots: "List<SlotName>"}, 2: {obj: "Object"}, 3: {obj: "PlainFunction"},
             7: {strict: "Boolean"}, 21: {count: "Index"}}
    return Plan(rule.layout, kind == "lexical-this", bit(test), first, second, third, flag, after)


def lower(plan):
    fields = ",\n            ".join(k + "Field" for k in plan.layout.names)
    lexical = "lexical" if plan.lexical else "! lexical"
    strict = "strict" if plan.strict == "true" else "! strict"
    home = "true" if plan.layout.optional_home else "s.home.is_some()"
    return f"""namespace Closure {{
    fn layout → List<SlotName> {{
        let names: List<Field> := [
            {fields},
        ];
        names.map(slot)
    }}

    fn listed_home(s: Slots) → Bool {{ {home} }}

    fn resolve(lexical, strict: Bool) → Mode {{
        if {lexical} {{
            {MODES[plan.first]}
        }} else {{
            if {strict} {{ {MODES[plan.second]} }} else {{ {MODES[plan.third]} }}
        }}
    }}

    fn create(rt: Runtime, q: Request) → Product {{
        let initial := CreationHeap::ready(Some(q.proto), layout);
        let strict := Strict::is_strict(q.body.code);
        let slots := Slots::mk(q.environment, q.private_env, q.params, q.body, None, rt.realm, active(rt.stack),
            resolve(q.lexical, strict), strict, None, q.source, [], [], None, {plan.is_class});
        let n := Parameters::profile(q.params.form).count;
        Product::mk(initial, ECMAScriptCall, None, slots, [length(n)])
    }}
}}"""


def emit(rule):
    return active(rule) if rule.clause == schema.ACTIVE else lower(read(rule))


def compare(rule, *, earlier=False):
    if rule.clause == schema.ACTIVE:
        code = active(rule, earlier=earlier).replace("Closure::active(", "Closure::candidate_active(")
        return code + """

theorem active_agrees(stack: List<Option<Closure::Owner>>): Closure::candidate_active(stack) = Closure::active(stack) {
    Refl()
}"""
    plan = read(rule)
    # Include the candidate's context search in the calculation. Compare
    # what the procedure initializes separately from the table entry.
    code = re.sub(r"\b(active|layout|resolve|create|listed_home)\b", r"candidate_\1", lower(plan))
    home = ("Closure::candidate_listed_home(c.slots) = true ∧ Closure::listed_home(c.slots) = false"
            if plan.layout.optional_home else "Closure::candidate_listed_home(c.slots) = Closure::listed_home(c.slots)")
    proof = "⟨Refl(), Refl()⟩" if plan.layout.optional_home else "Refl()"
    return code + f"""

theorem creation_agrees(rt: Closure::Runtime, q: Closure::Request):
    Closure::candidate_create(rt, q) = Closure::create(rt, q)
{{
    Refl()
}}

theorem created_home(rt: Closure::Runtime, q: Closure::Request):
    {home.replace("c.slots", "Closure::create(rt, q).slots")}
{{
    {proof}
}}"""
