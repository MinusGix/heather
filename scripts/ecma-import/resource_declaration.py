"""The draft splits Evaluation into three wrappers and BindingEvaluation.

Reuse the release reader through both initializer arms. They converge
before acquiring a resource and changing the completion marker on the
final write. Keep the selected Reference live through both effects.
"""
import bound_draft
import bound_grammar
import constant_grammar
import declaration_model as decl
import draft
import lexical_schema
import syntax_grammar
from references import Reader
from source import DIRECTORY, clauses, pinned_snapshot, read_algorithms
from statement_schema import LEXICAL, PRODUCTIONS as RELEASE, SYNTAX

OUTPUT = DIRECTORY / "resource_declarations.hthr"
BINDING = "sec-bindingevaluation"
SIGNATURE = ("Runtime Semantics: BindingEvaluation ( _kind_: ~normal~, ~sync-dispose~, or ~async-dispose~, ): "
             "either a normal completion containing ~unused~ or an abrupt completion")
HEADERS = {LEXICAL: SYNTAX[LEXICAL], BINDING: SIGNATURE}
STATIC = (lexical_schema.CLAUSE, bound_grammar.CLAUSE, constant_grammar.CLAUSE)
LEXICAL_PRODUCTION = lexical_schema.LEXICAL
PRODUCTIONS = {
    LEXICAL: {
        LEXICAL_PRODUCTION: "draft_lexical",
        lexical_schema.USING: "using_declaration",
        lexical_schema.AWAIT: "await_using_declaration",
    },
    BINDING: {p: "draft_" + name for p, name in RELEASE[LEXICAL].items() if p != LEXICAL_PRODUCTION},
}
MODES = {
    "draft_lexical": ("~normal~", "Plain"),
    "using_declaration": ("~sync-dispose~", "Using(g, SyncDispose)"),
    "await_using_declaration": ("~async-dispose~", "Using(g, AsyncDispose)"),
}


NODES = ("LexicalDeclaration", "UsingDeclaration", "AwaitUsingDeclaration", "BindingList", "LexicalBinding")
SHAPES = {**{n: bound_draft.SHAPES[n] for n in NODES}, **bound_grammar.KEYWORDS,
          "AwaitUsingDeclarationHead": ("`await` [no LineTerminator here] `using`",)}


def heading(node):
    return node + " :" if node == "AwaitUsingDeclarationHead" else bound_draft.definition(node)


def grammar(text):
    return syntax_grammar.source(text, SHAPES, heading)[0]


def check_static(text):
    # The extension uses these two shared operations, also checked by review.py.
    for group in (bound_grammar, constant_grammar):
        if not bound_draft.extension(clauses(text, [group.CLAUSE])[group.CLAUSE], group.OP):
            raise ValueError(f"missing {group.OP} for using declarations")


def rules(text):
    grammar(text)
    check_static(text)
    if lexical_schema.source(text, extended=True)[0] != lexical_schema.source(pinned_snapshot())[0]:
        raise ValueError("changed lexical early errors")
    return read_algorithms(text, headers={}, productions=PRODUCTIONS, syntax=HEADERS)


def wrapper(r, name):
    token, arg = MODES[name]
    r.expect(f"Perform ? BindingEvaluation of |BindingList| with argument {token}.")
    r.expect("Return ~empty~.")
    context = "" if arg == "Plain" else "g: Registration::Ledger<S>, "
    return f"""    fn {name}<S, R>({context}list: Group<S, R>) → Statement::Run<S, Option<R>> {{
        λ k => list({arg}, λ _ => k(Statement::Record::mk(Normal(None), None)), k)
    }}"""


def binding(r, name):
    kind = r.names["_kind_"]
    if name == "draft_comma_binding":
        r.expect(f"Perform ? BindingEvaluation of the derived |BindingList| with argument {kind}.")
        r.expect(f"Return ? BindingEvaluation of |LexicalBinding| with argument {kind}.")
        return """    fn draft_comma_binding<S, R>(list, last: Group<S, R>) → Group<S, R> {
        λ mode done exit => list(mode, λ _ => last(mode, done, exit), exit)
    }"""
    if name in ("draft_bare_binding", "draft_pattern_binding"):
        r.expect(f"Assert: {kind} is ~normal~.")
    if name == "draft_bare_binding":
        ref = r.bind(f"! ResolveBinding({decl.LOOKUP})")
        r.expect(f"Perform ! InitializeReferencedBinding({ref}, *undefined*).")
        r.expect("Return ~unused~.")
        return """    fn draft_bare_binding<S, R>(q: Site<S>, id: Names::BindingIdentifier) → Group<S, R> {
        λ mode => match mode {
            Plain => λ done => bare_binding(q, id, λ _ => done(Unused)),
            Using(_, _) => λ _ _ _ => None,
        }
    }"""
    if name == "draft_pattern_binding":
        value = decl.operand(r, {})
        env = r.bind(decl.CURRENT)
        r.expect(f"Return ? BindingInitialization of |BindingPattern| with arguments {value} and {env}.")
        return """    fn draft_pattern_binding<S, R>(
        q: Site<S>,
        eval: Expression<S, R>,
        bind: Value → Binding::Chain<S> → Child<S, Unit, R>,
    ) → Group<S, R> {
        λ mode => match mode {
            Plain => pattern_binding(q, eval, bind),
            Using(_, _) => λ _ _ _ => None,
        }
    }"""
    if name != "draft_value_binding":
        raise ValueError(f"unexpected BindingEvaluation target {name}")
    ref, value = decl.value(r, {})
    r.expect(f"If {kind} is not ~normal~, then")
    r.expect(f"Assert: IsUnresolvableReference({ref}) is *false*.", 1)
    base = r.bind(f"{ref}.[[Base]]", 1)
    r.expect(f"Assert: {base} is a Declarative Environment Record.", 1)
    r.expect(f"Perform ? AddDisposableResource({base}.[[DisposableResourceStack]], {value}, {kind}).", 1)
    r.expect(f"Perform ? InitializeReferencedBinding({ref}, {value}).")
    r.expect("Return ~unused~.")
    return """    fn draft_value_binding<S, R>(q: Site<S>, id: Names::BindingIdentifier, rhs: Initializer<S, R>) → Group<S, R> {
        let name := Names::spelling(id);
        λ mode done exit s => insist(
            Binding::resolve(q.running(s), name, Omitted, q.code, q.global),
            λ ref t => {
                let finish := λ (v: Value) (u: S) => {
                    let write := λ (w: S) => dispatch(ref, v, λ init => propagate(init, λ _ => done(Unused), exit, w));
                    match mode {
                        Plain => write(u),
                        Using(g, kind) => match ref {
                            Binding(base, _, _) => match base.declarative {
                                Some(handle) => {
                                    let add := Registration::add(g.ctx, kind, Registration::Input::Initializer(v));
                                    propagate(g.at_handle(handle, add), λ _ => write, exit, u)
                                },
                                None => None,
                            },
                            _ => None,
                        },
                    }
                };
                match rhs {
                    AnonymousFunction(make) => make(name, λ obj => finish(Object(obj)), exit, t),
                    Ordinary(eval) => eval(λ target => propagate(
                        q.ops.get_value(target), λ read => finish(read.value), exit,
                    ), exit, t),
                }
            },
            s,
        )
    }"""


def definition(rule):
    if PRODUCTIONS[rule.clause].get(rule.production) != rule.name:
        raise ValueError("wrong resource declaration production")
    reader = Reader(rule)
    code = (wrapper if rule.clause == LEXICAL else binding)(reader, rule.name)
    reader.finish()
    return f"""// ECMA-262 draft #{rule.clause}
// {rule.production}
namespace Declaration {{
{code}
}}"""


def render(selected):
    return f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/disposal.py --write.
import self::registration;
import self::declaration_steps;
import self::resource_declaration_inputs;

""" + "\n\n".join(map(definition, selected)) + "\n"


LIMITS = (
    "A bare lexical binding agrees after the declaration discards the success token (empty versus unused).",
    "An initialized identifier agrees after discarding that token when each reached write returns normally. "
    "The draft propagates a failed write and the release asserts success.",
)


def comparison(text):
    # Keep the new using wrappers out of the release count. Check all
    # seven against the pinned draft, then compare the five common cases.
    out = []
    for rule in rules(text):
        name = rule.name
        candidate = "candidate_" + name
        out.append(definition(rule).replace(f"fn {name}<", f"fn {candidate}<"))
        out.append(f"""namespace Declaration {{
    theorem {candidate}_matches<S, R>: {candidate}<S, R> = {name}<S, R> {{ Refl() }}
}}""")
    out.append("""namespace Declaration {
    theorem lexical_agrees<S, R>(xs: Step<S, R>):
        lexical_declaration(xs) = candidate_draft_lexical(λ _ => xs)
    { Refl() }

    theorem comma_agrees<S, R>(xs, x: Step<S, R>):
        comma_binding(xs, x) = candidate_draft_comma_binding(λ _ => xs, λ _ => x, Plain)
    { Refl() }

    theorem bare_agrees<S, R>(q: Site<S>, id: Names::BindingIdentifier, done: S → Option<R>):
        bare_binding(q, id, λ _ => done) = candidate_draft_bare_binding(q, id, Plain, λ _ => done)
    { Refl() }

    theorem pattern_agrees<S, R>(q: Site<S>, e: Expression<S, R>, bind: Value → Binding::Chain<S> → Child<S, Unit, R>):
        pattern_binding(q, e, bind) = candidate_draft_pattern_binding(q, e, bind, Plain)
    { Refl() }

    theorem initialized_agrees<S, R>(q: Site<S>, id: Names::BindingIdentifier, rhs: Initializer<S, R>,
        s: S, post: S → Sort, ok: Writable(q, id, rhs, post, s)):
        Agree(value_binding(q, id, rhs), candidate_draft_value_binding(q, id, rhs, Plain), post, s)
    { plain_value(q, id, rhs, post, s, ok) }

    theorem list_agrees<S, R>(
        q: Site<S>, keyword: Names::LetOrConst, xs: Names::BindingList, data: Inputs<S, R>(xs),
        valid: ∥Lexical::valid(keyword, xs)∥, k: Exit<S, R>, s: S,
        ok: RequiresList<S, R>(q, xs, data, λ _ => Unit, s),
    ): run(q, keyword, xs, data, valid, k, s) = candidate_draft_lexical(groups(q, xs, data), k, s)
    { versions<S, R>(q, keyword, xs, data, valid, k, s, ok) }
}""")
    return "\n\n".join(out)
