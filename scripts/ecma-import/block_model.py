"""BlockDeclarationInstantiation, including both optional host branches.

The reader binds every name at its definition and recognizes the two
nested loops. Keep the immutable flag, each deletion flag, both Boolean
guards, the four function productions and the final strict flag separate.
"""
from dataclasses import dataclass, replace
import re
from textwrap import dedent

from declarative import boolean
from references import Reader
from source import PARAMETER

WEB = "sec-block-level-function-declarations-web-legacy-compatibility-semantics"
OLD = "sec-web-compat-blockdeclarationinstantiation"
CREATE = "step-blockdeclarationinstantiation-createmutablebinding"
FILL = "step-blockdeclarationinstantiation-initializebinding"
RESULTS = {"LexicallyScopedDeclarations": "List<Node>", "BoundNames": "List<String>",
           "IsConstantDeclaration": "Boolean", "InstantiateFunctionObject": "PlainFunction"}
FUNCTIONS = {
    "FunctionDeclaration": ("Function", "HoistFunction"),
    "GeneratorDeclaration": ("Generator", "HoistGenerator"),
    "AsyncFunctionDeclaration": ("Async", "HoistAsync"),
    "AsyncGeneratorDeclaration": ("AsyncGenerator", "HoistAsyncGen"),
}


def host(anchor):
    return (f'[id="{anchor}", normative-optional] If the host is a web browser or otherwise supports '
            f'<emu-xref href="#{WEB}" title></emu-xref>, then')


def each(r, source, depth):
    name, = r.match("For each element (" + PARAMETER.pattern + ") of " + re.escape(source + ", do"), depth)
    if name in r.bound:
        raise ValueError(f"step {r.index}: duplicate loop variable {name}")
    r.bound.add(name)
    return name


@dataclass(frozen=True)
class Plan:
    constant: str
    immutable: str
    check: str
    legacy: str
    mutable: str
    kinds: tuple[str, ...]
    strict: str
    after: dict


def read(rule, *, draft=False):
    r = Reader(rule)
    env = r.names["_env_"]
    ds = r.bind(f"the LexicallyScopedDeclarations of {r.names['_code_']}")
    private = r.bind("the running execution context's PrivateEnvironment")
    item = each(r, ds, 0)
    name = each(r, f"the BoundNames of {item}", 1)
    constant = boolean(r, f"If IsConstantDeclaration of {item} is ", ", then", 2)
    immutable = boolean(r, f"Perform ! {env}.CreateImmutableBinding({name}, ", ").", 3)
    r.expect("Else,", 2)
    r.expect(host(CREATE), 3)
    check = boolean(r, f"If ! {env}.HasBinding({name}) is ", ", then", 4)
    create = f"Perform ! {env}.CreateMutableBinding({name}, "
    legacy = boolean(r, create, ").", 5)
    r.expect("Else,", 3)
    mutable = boolean(r, create, ").", 4)

    kind = r"(?:a (?=\|[FG])|an (?=\|A))\|([A-Za-z]+)\|"
    kinds = r.match(f"If {item} is either " + ", ".join([kind] * 3) + ", or " + kind + ", then", 1)
    if set(kinds) != FUNCTIONS.keys():
        raise ValueError("expected the four function declaration productions")
    fn = r.bind(f"the sole element of the BoundNames of {item}", 2)
    operation = "InstantiateFunctionDeclaration" if draft else "InstantiateFunctionObject"
    obj = r.bind(f"{operation} of {item} with arguments {env} and {private}", 2)
    r.expect(host(FILL), 2)
    r.expect(f"If the binding for {fn} in {env} is an uninitialized binding, then", 3)
    init = f"Perform ! {env}.InitializeBinding({fn}, {obj})."
    r.expect(init, 4)
    r.expect("Else,", 3)
    r.expect(f"Assert: {item} is a |FunctionDeclaration|.", 4)
    strict = boolean(r, f"Perform ! {env}.SetMutableBinding({fn}, {obj}, ", ").", 4)
    r.expect("Else,", 2)
    r.expect(init, 3)
    r.expect("Return ~unused~.")
    r.finish()
    after = {2: {private: "PrivateEnvironment|Null"}, 3: {item: "Node"}, 4: {name: "String"},
             14: {fn: "String"}, 15: {obj: "PlainFunction"}}
    return Plan(constant, immutable, check, legacy, mutable, kinds, strict, after)


def earlier(text, rule):
    """Follow both ES2025 replacement links. Preserve the non-web arms."""
    sections = re.findall(r'<emu-annex id="' + OLD + r'">\s*(.*?)\s*</emu-annex>', text, re.S)
    if len(sections) != 1:
        raise ValueError("missing or duplicate BlockDeclarationInstantiation annex")
    title = "<h1>Changes to BlockDeclarationInstantiation</h1>"
    if not sections[0].startswith(title):
        raise ValueError("unexpected block instantiation annex title")
    remainder = sections[0][len(title):].strip()
    steps = list(rule.steps)
    for anchor, level in ((CREATE, 3), (FILL, 2)):
        intro = (f"<p>During BlockDeclarationInstantiation the following steps are performed in place of step "
                 f'<emu-xref href="#{anchor}"></emu-xref>:</p>')
        heading = f'<emu-alg replaces-step="{anchor}">'
        if text.count(heading) != 1 or not remainder.startswith(intro):
            raise ValueError(f"expected one replacement for {anchor}")
        remainder = remainder[len(intro):].lstrip()
        body, end, remainder = remainder.partition("</emu-alg>")
        if not end or not body.startswith(heading):
            raise ValueError(f"wrong replacement for {anchor}")
        replacement = dedent(body[len(heading):]).strip("\n").splitlines()
        if anchor == FILL:
            if not replacement or replacement[0] != "1. Perform the following steps:":
                raise ValueError("expected a group of initialization steps")
            replacement = replacement[1:]
        else:
            replacement = ["  " + line for line in replacement]
        remainder = remainder.strip()

        pad = "  " * level
        prefix = pad + f'1. [id="{anchor}"] '
        note = f' NOTE: This step is replaced in section <emu-xref href="#{OLD}"></emu-xref>.'
        matches = [i for i, line in enumerate(steps) if line.startswith(prefix) and line.endswith(note)]
        if len(matches) != 1:
            raise ValueError(f"missing or duplicate anchor {anchor}")
        i, = matches
        ordinary = steps[i].removeprefix(prefix).removesuffix(note)
        steps[i:i + 1] = [pad + "1. " + host(anchor), *(pad + line for line in replacement),
                          pad + "1. Else,", pad + "  1. " + ordinary]
    if remainder:
        raise ValueError("unconsumed block instantiation annex")
    return replace(rule, steps=tuple(steps))


def test(value, bit):
    return value if bit == "true" else "! " + value


def lower(plan):
    cases = []
    for kind in plan.kinds:
        constructor, tag = FUNCTIONS[kind]
        cases.append(f"            {constructor}(x) => Some({tag}(x)),")
    alternatives = "\n".join(cases)
    return f"""namespace BlockInit {{
    fn claim(env: DeclarativeEnvironment, name: JSString, constant, web: Bool) → Option<DeclarativeEnvironment> {{
        if {test('constant', plan.constant)} {{
            env.visit(name, λ miss => Some(env.create_immutable_binding(name, {plan.immutable}, miss)), λ _ _ => None)
        }} else {{
            if web {{
                if {test('env.has_binding(name)', plan.check)} {{
                    env.visit(name, λ miss => Some(env.create_mutable_binding(name, {plan.legacy}, miss)), λ _ _ => None)
                }} else {{
                    Some(env)
                }}
            }} else {{
                env.visit(name, λ miss => Some(env.create_mutable_binding(name, {plan.mutable}, miss)), λ _ _ => None)
            }}
        }}
    }}

    fn reserve(names: List<JSString>, constant, web: Bool) → DeclarativeEnvironment → Option<DeclarativeEnvironment> {{
        match names {{
            [] => λ env => Some(env),
            [name, .._] with (rest) => λ env => match claim(env, name, constant, web) {{
                None => None,
                Some(next) => rest(next),
            }},
        }}
    }}

    fn function(part: Part::Node) → Option<Names::HoistableDeclaration> {{
        match part {{
{alternatives}
            _ => None,
        }}
    }}

    fn fill(
        env: DeclarativeEnvironment,
        name: JSString,
        value: Value,
        f: Names::HoistableDeclaration,
        web: Bool,
        cell: LocalBinding,
    ) → env.entries(name) = Some(cell) → Option<DeclarativeEnvironment> {{
        match cell {{
            LocalBinding::mk(mode, None) => λ hit => Some(env.initialize_binding(name, value, mode, hit)),
            LocalBinding::mk(_, Some(_)) => λ _ => if web {{
                match f {{
                    HoistFunction(_) => match env.set_mutable_binding(name, value, {plan.strict}) {{
                        Ok(next) => Some(next),
                        Err(_) => None,
                    }},
                    _ => None,
                }}
            }} else {{
                None
            }},
        }}
    }}

    fn initialize(
        env: DeclarativeEnvironment,
        name: JSString,
        value: Value,
        f: Names::HoistableDeclaration,
        web: Bool,
    ) → Option<DeclarativeEnvironment> {{
        env.visit(name, λ _ => None, fill(env, name, value, f, web))
    }}

    fn enter<S>(ctx: Context<S>, private_env: Option<ℕ>, part: Part::Node, s: State<S>) → Option<State<S>> {{
        match reserve(Part::bindings(part), Part::constant(part), ctx.web, s.env) {{
            None => None,
            Some(env) => match function(part) {{
                None => Some(State::mk(env, s.objects)),
                Some(f) => match Part::bindings(part) {{
                    [name] => {{
                        let (id, objects) := ctx.instantiate(f, ctx.handle, private_env, s.objects);
                        match initialize(env, name, Object(id), f, ctx.web) {{
                            None => None,
                            Some(next) => Some(State::mk(next, objects)),
                        }}
                    }},
                    _ => None,
                }},
            }},
        }}
    }}

    fn declarations<S>(ctx: Context<S>, private_env: Option<ℕ>, ds: List<Scope::Item>) → State<S> → Option<State<S>> {{
        match ds {{
            [] => λ s => Some(s),
            [Inner(part), .._] with (rest) => λ s => match enter(ctx, private_env, part, s) {{
                None => None,
                Some(t) => rest(t),
            }},
            _ => λ _ => None,
        }}
    }}

    fn instantiate<S>(ctx: Context<S>, body: Code, s: State<S>) → Option<State<S>> {{
        let ds := region(body).lexical.declarations;
        let private_env := ctx.private_env;
        declarations(ctx, private_env, ds, s)
    }}
}}"""


def emit(rule):
    return lower(read(rule))


def compare(rule, text, *, old, draft):
    candidate = earlier(text, rule) if old else rule
    plan = read(candidate, draft=draft)
    # Rename all local definitions and references, including helpers in
    # the nested loops. Check the complete result for every object state.
    code = lower(plan)
    names = re.findall(r"^    fn (\w+)", code, re.M)
    for name in names:
        code = re.sub(r"(?<![.\w])" + name + r"(?=[(<])", "candidate_" + name, code)
    return code + """

theorem block_instantiation_agrees<S>(ctx: BlockInit::Context<S>, body: BlockInit::Code, s: BlockInit::State<S>):
    BlockInit::candidate_instantiate(ctx, body, s) = BlockInit::instantiate(ctx, body, s)
{
    Refl()
}"""
