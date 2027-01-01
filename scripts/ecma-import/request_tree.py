"""ESMeta projections of the released ModuleRequest operations.

ESMeta parses the entire attribute search. The loaded-record filter
and its assertion remain prose, including one abstract operation call.
"""
from module_schema import EQUAL, IMPORTED, LOCAL_NAMES
from structured import require
import tree_patterns as t

SEARCH = (
    "Let _records_ be a List consisting of each LoadedModuleRequest Record _r_ of _referrer_.[[LoadedModules]] "
    "such that ModuleRequestsEqual(_r_, _request_) is *true*.",
    "_records_ has exactly one element, since LoadRequestedModules has completed successfully on _referrer_ "
    "prior to invoking this abstract operation",
)


def names():
    empty = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
    append = t.node("AppendStep", elem=t.read("i", "LocalName"), ref=t.variable("localNames"))
    loop = t.for_each("an Import Entry Record", "i", t.read("importEntries"), append)
    return t.steps(t.let("localNames", empty), loop, t.returns(t.read("localNames")))


def equality():
    def count(var):
        return t.node("NumberOfExpression", name="elements", pre=None, expr=t.read(var), exclude=None)

    def same(slot):
        return t.pair(t.read("l", slot), t.read("r", slot))

    attrs = "an Import Attribute Record"
    difference = t.pair(t.read("left", "Specifier"), t.read("right", "Specifier"), True)
    length = t.binary(t.read("leftAttrsCount"), "NEq", t.read("rightAttrsCount"))
    element = t.node("SuchThat", tyOpt=attrs, x=t.variable("r"), cond=t.compound(same("Key"), "And", same("Value")))
    target = t.node("ContainsCondition", list=t.read("rightAttrs"), negation=True, target=element)
    return t.steps(
        t.guard(difference, t.returns(t.bit("specifier"))),
        t.let("leftAttrs", t.read("left", "Attributes")), t.let("rightAttrs", t.read("right", "Attributes")),
        t.let("leftAttrsCount", count("leftAttrs")), t.let("rightAttrsCount", count("rightAttrs")),
        t.guard(length, t.returns(t.bit("size"))),
        t.for_each(attrs, "l", t.read("leftAttrs"), t.guard(target, t.returns(t.bit("missing")))),
        t.returns(t.bit("complete")))


def search():
    item = t.node("SoleElementExpression", list=t.read("records"))
    return t.steps(t.prose(SEARCH[0]), t.prose(SEARCH[1], True), t.let("record", item),
                   t.returns(t.read("record", "Module")), declared={0: "r"})


def witness(rule, body, prose):
    if rule.clause == IMPORTED:
        require(prose == list(SEARCH), "unrecognized loaded-module search")
        t.project(body, search())
        return """theorem tree_loaded(rows: List<Module::Loaded>, q: Module::Request):
    Module::get_imported_module(rows, q) =
        match rows.filter(λ x => Module::requests_equal(Module::Request::mk(x.specifier, x.attributes), q)) {
            [one] => Some(one.module_id),
            _ => None,
        }
{ Refl() }"""
    require(not prose, "unexpected prose in request comparison or name selection")
    if rule.clause == LOCAL_NAMES:
        t.project(body, names())
        return """theorem tree_local_names(xs: List<Module::ImportEntry>, x: Module::ImportEntry):
    Module::imported_local_names([x, ..xs]) = [x.local_name, ..Module::imported_local_names(xs)]
{ Refl() }

theorem tree_local_nil: Module::imported_local_names([]) = [] { Refl() }"""
    require(rule.clause == EQUAL, "unrecognized module request tree")
    bits = t.project(body, equality())
    return f"""theorem tree_requests(x, y: Module::Request):
    Module::requests_equal(x, y) =
        if x.specifier == y.specifier {{
            if x.attributes.len() == y.attributes.len() {{
                if x.attributes.all(λ a => y.attributes.any(λ b => a.key == b.key && a.value == b.value)) {{
                    {bits["complete"]}
                }} else {{ {bits["missing"]} }}
            }} else {{ {bits["size"]} }}
        }} else {{ {bits["specifier"]} }}
{{ Refl() }}"""
