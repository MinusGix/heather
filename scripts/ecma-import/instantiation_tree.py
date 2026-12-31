"""Check parameterized runtime SDO targets and all their ESMeta steps."""
import instantiation_grammar as g
from function_tree import literal
from structured import require
from tree_patterns import bit, field, let, node, op, project, read, returns, steps

# The parser spells out the words of the internal ECMAScript type.
# Check the receiver variant, both argument names and their full types.
def heading(alt):
    def param(name, ty):
        return node("Param", name=name, ty=ty, kind=node("Normal"))

    params = [param("env", "an Environment Record"), param("privateEnv", "a Private Environment Record or *null*")]
    return node("SyntaxDirectedOperationHead",
                target=node("Target", lhsName=alt.node, idx=alt.index, subIdx=alt.sub),
                methodName=alt.method, isStatic=False, withParams=params, retTy="an E C M A Script Function Object")


def collect(found, name, head, obj):
    data = head.get("SyntaxDirectedOperationHead")
    if data is None or data["methodName"] not in g.OPS:
        return
    require(name in g.EXPLICIT and name not in found, f"unexpected function instantiation target {name}")
    first = g.EXPLICIT[name]
    alt, = (a for a in g.variants(first.node, first.method) if a.target == name)
    project(head, heading(alt))
    found[name] = obj


# Derive the expected name, *internal* prototype, body node and any
# additional public prototype independently of the ecmarkup reader.
FORMS = {
    "FunctionDeclaration": ("function_decl", "Function", "FunctionBody", None),
    "GeneratorDeclaration": ("generator", "Generator", "GeneratorBody", "GeneratorPrototype"),
    "AsyncGeneratorDeclaration": ("async_generator", "AsyncGen", "AsyncGeneratorBody", "AsyncGeneratorPrototype"),
    "AsyncFunctionDeclaration": ("async_decl", "Async", "AsyncFunctionBody", None),
}


def nt(symbol):
    return node("NonterminalLiteral", ordinal=None, name=symbol, flags=[], hasArticle=False)


def sdo(symbol, method, *args, prefix=None):
    return node("InvokeSyntaxDirectedOperationExpression", base=nt(symbol), name=method, args=list(args),
                prefix=prefix, tag=node("None"))


def intrinsic(base, *props):
    return node("IntrinsicExpression", intr=node("Intrinsic", base=base, props=list(props)))


def perform(call):
    return node("PerformStep", expr=call)


def pattern(a):
    if a.method == g.CREATE:
        return steps(returns(sdo(a.node, g.IMPLEMENT[a.node], read("env"), read("privateEnv"))))
    _, _, body, parent = FORMS[a.node]
    function = body.removesuffix("Body")
    if parent:
        function += "Function"
    block = []
    if a.index == 0:
        block.append(let("name", sdo("BindingIdentifier", "StringValue", prefix="the")))
    block.append(let("sourceText", node("SourceTextExpression", expr=nt(a.node))))
    block.append(let("F", op("OrdinaryFunctionCreate", intrinsic(function, "prototype"), read("sourceText"),
                             nt("FormalParameters"), nt(body), node("EnumLiteral", name="non-lexical-this"),
                             read("env"), read("privateEnv"))))
    block.append(perform(op("SetFunctionName", read("F"), read("name") if a.index == 0 else literal("default"))))
    if parent:
        block.append(let("prototype", op("OrdinaryObjectCreate", intrinsic(parent))))
        props = [[field("Value"), read("prototype")], [field("Writable"), bit("w")],
                 [field("Enumerable"), bit("e")], [field("Configurable"), bit("c")]]
        desc = node("RecordExpression", tname="PropertyDescriptor", fields=props, form=node("SyntaxLiteral", prefix=None))
        block.append(perform(op("! DefinePropertyOrThrow", read("F"), literal("prototype"), desc)))
    elif function == "Function":
        block.append(perform(op("MakeConstructor", read("F"))))
    block.append(returns(read("F")))
    return steps(*block)


def witness(rule, alt, parsed, prose=()):
    require(not prose, f"{rule.name}: expected structured instantiation")
    values = project(parsed["body"], pattern(alt))
    op, tag, body, parent = FORMS[alt.node]
    fn = "Instantiate::" + op
    named = alt.index == 0
    child = "id, ps" if named else "ps"
    constructor = ("Named" if named else "Unnamed") + tag
    params = ("id: Names::BindingIdentifier, " if named else "") + "ps: Names::FormalParameters"
    branch = fn + ("_named" if named else "_default") + f"(q, {child})"
    if g.METHOD[rule.clause] == g.CREATE:
        lhs = f"{fn}(q, {constructor}({child}))"
        rhs = branch
    else:
        lhs = branch
        label = "Names::spelling(id)" if named else 'JSString::ascii("default")'
        outer = "q.site.outer" if named else "ModuleCode"
        proto = body.removesuffix("Body") + ("Function" if parent else "") + "Prototype"
        args = f"Instantiate::request(q, {proto}, ps, {outer})"
        f = f"Instantiate::named(Closure::create(q.realm.runtime, {args}), {label})"
        if parent:
            rhs = f"Instantiate::attach(q, {f}, {parent}, {values['w']}, {values['e']}, {values['c']})"
        elif body == "FunctionBody":
            rhs = f"Instantiate::promote(q, {f}, ⟨Refl(), Refl(), Refl()⟩)"
        else:
            rhs = f"Instantiate::Instance::mk({f}, None)"
    title = f"esmeta_{op}_{alt.index}_{g.METHOD[rule.clause]}"
    return f"// {alt.target}\ntheorem {title}(q: Instantiate::Inputs, {params}):\n    {lhs} =\n    {rhs}\n{{ Refl() }}"
