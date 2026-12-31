"""Check the block loops against the ESMeta tree.

Each loop gets its own equations, including the order in which the store
is passed to the rest of the loop. The five pieces of prose include the
host guards and an uninitialized-binding test. Consume each in place.
"""
from declarative_tree import boolean, branch, ref, unused, var
from structured import block, require, reference, substeps, unwrap, variable


def sdo(base, name, *args, article=False):
    call = {"base": base, "name": name, "args": list(args), "prefix": "the" if article else None,
            "tag": {"None": {}}}
    return {"InvokeSyntaxDirectedOperationExpression": call}


def method(expr, receiver, operation):
    marked = unwrap(expr, "ReturnIfAbruptExpression")
    call = unwrap(marked["expr"], "InvokeMethodExpression")
    access = {"base": receiver, "kind": {"Component": {"hasPostfix": False}},
              "name": operation, "form": {"Dot": {}}}
    require(marked["check"] is False and call["tag"] == {"None": {}} and call["access"] == {"Access": access},
            f"expected ! {operation} on the block environment")
    return call["args"]


def perform(step, receiver, op, *args, flag=False):
    got = method(unwrap(step, "PerformStep")["expr"], receiver, op)
    if flag:
        *got, last = got
    require(got == list(args), f"wrong arguments to {op}")
    if flag:
        return boolean(last)


def condition(step):
    item = unwrap(step, "IfStep")
    cond = unwrap(item["cond"], "IsAreCondition")
    left, = cond["left"]
    right, = cond["right"]
    require(cond["negation"] is False, "unexpected negated condition")
    return left, boolean(right), item["thenStep"], item["elseStep"]


def declaration_type(node, types):
    return {"TypeCheckCondition": {"expr": node, "negation": False, "ty": [types]}}


def unparsed(step, expected):
    data = unwrap(unwrap(step, "YetStep")["expr"], "YetExpression")
    require(data["str"] == expected and data["block"] is not None, "unexpected optional host branch")
    child, = substeps(data["block"])
    return child


def expect(line):
    return line.strip().removeprefix("1. ")


class Tree:
    def __init__(self, rule):
        self.code = ref(var(rule.parameters[0][0][1:-1]))
        self.env = var(rule.parameters[1][0][1:-1])
        self.names = {name[1:-1] for name, _ in rule.parameters}

    def fresh(self, node):
        name = variable(node)
        require(name not in self.names, "duplicate binder in block instantiation")
        self.names.add(name)
        return ref(node)

    def let(self, step, expr):
        data = unwrap(step, "LetStep")
        require(data["expr"] == expr, "wrong initializer in block instantiation")
        return self.fresh(data["variable"])

    def loop(self, step, expected):
        data = unwrap(step, "ForEachStep")
        require(data["ty"] is None and data["forward"] is True and data["expr"] == expected,
                "expected forward traversal of the declaration or name list")
        return self.fresh(data["variable"]), block(data["body"])

    def names_loop(self, loop, declaration, guards):
        name, (choose,) = self.loop(loop, sdo(declaration, "BoundNames", article=True))
        test, positive, yes, no = condition(choose)
        require(test == sdo(declaration, "IsConstantDeclaration"), "expected IsConstantDeclaration")
        immutable, = block(yes)
        strict = perform(immutable, self.env, "CreateImmutableBinding", name, flag=True)
        web, other = block(no)
        test, exists, create, skip = condition(unparsed(web, guards[0]))
        require(skip is None and method(test, self.env, "HasBinding") == [name], "wrong name test")
        new, = block(create)
        permitted = perform(new, self.env, "CreateMutableBinding", name, flag=True)
        default = perform(unparsed(other, guards[1]), self.env, "CreateMutableBinding", name, flag=True)
        return positive, strict, exists, permitted, default

    def functions(self, step, declaration, private, guards):
        types = ("an |AsyncFunctionDeclaration| Parse Node, an |AsyncGeneratorDeclaration| Parse Node, "
                 "a |FunctionDeclaration| Parse Node, or a |GeneratorDeclaration| Parse Node")
        yes, _ = branch(step, declaration_type(declaration, types))
        sole, call, host, default = block(yes)
        names = sdo(declaration, "BoundNames", article=True)
        name = self.let(sole, {"SoleElementExpression": {"list": names}})
        obj = self.let(call, sdo(declaration, "InstantiateFunctionObject", ref(self.env), private))
        require(guards[3] == f"the binding for _{reference(name)}_ in _{variable(self.env)}_ is an uninitialized binding",
                "wrong name or record in the uninitialized test")
        test = {"ExpressionCondition": {"expr": {"YetExpression": {"str": guards[3], "block": None}}}}
        yes, no = branch(unparsed(host, guards[2]), test, otherwise=True)
        init, = block(yes)
        perform(init, self.env, "InitializeBinding", name, obj)
        check, write = block(no)
        require(unwrap(check, "AssertStep")["cond"] == declaration_type(declaration, "a |FunctionDeclaration| Parse Node"),
                "expected an ordinary function for a repeated binding")
        flag = perform(write, self.env, "SetMutableBinding", name, obj, flag=True)
        perform(unparsed(default, guards[4]), self.env, "InitializeBinding", name, obj)
        return flag


def witness(rule, body, prose):
    # Opaque phrases must agree with the pinned source, at the same step.
    guards = [expect(rule.steps[i]) for i in (7, 10, 15, 16, 21)]
    guards[3] = guards[3].removeprefix("If ").removesuffix(", then")
    require(prose == guards, "expected exactly five unparsed block fragments")
    tree = Tree(rule)
    first, second, loop, end = block(body)
    declarations = tree.let(first, sdo(tree.code, "LexicallyScopedDeclarations", article=True))
    access = {"base": {"RunningExecutionContext": {}}, "name": "PrivateEnvironment",
              "kind": {"Component": {"hasPostfix": False}}, "form": {"Apo": {"desc": None}}}
    private = tree.let(second, ref({"Access": access}))
    item, (names, function) = tree.loop(loop, declarations)
    flags = tree.names_loop(names, item, guards)
    strict = tree.functions(function, item, private, guards)
    unused(end)
    return equations(*flags, strict)


def equations(positive, strict, exists, allowed, ordinary, replace):
    return f"""namespace BlockInit {{
    theorem esmeta_claim(env: DeclarativeEnvironment, x: JSString, c, web: Bool):
        claim(env, x, c, web) =
        if {'c' if positive == 'true' else '! c'} {{
            env.visit(x, λ h => Some(env.create_immutable_binding(x, {strict}, h)), λ _ _ => None)
        }} else {{
            if web {{
                if {'env.has_binding(x)' if exists == 'true' else '! env.has_binding(x)'} {{
                    env.visit(x, λ h => Some(env.create_mutable_binding(x, {allowed}, h)), λ _ _ => None)
                }} else {{ Some(env) }}
            }} else {{
                env.visit(x, λ h => Some(env.create_mutable_binding(x, {ordinary}, h)), λ _ _ => None)
            }}
        }}
    {{ Refl() }}

    theorem esmeta_names(env: DeclarativeEnvironment, x: JSString, xs: List<JSString>, c, web: Bool):
        reserve([], c, web, env) = Some(env)
        ∧ reserve([x, ..xs], c, web, env) = match claim(env, x, c, web) {{
            None => None,
            Some(next) => reserve(xs, c, web, next),
        }}
    {{ ⟨Refl(), Refl()⟩ }}

    theorem esmeta_initialize(env: DeclarativeEnvironment, x: JSString, obj: ℕ, f: Names::HoistableDeclaration,
        web: Bool, cell: LocalBinding, hit: env.entries(x) = Some(cell)):
        initialize(env, x, Object(obj), f, web) = match cell.value {{
            None => Some(env.replace_entry(x, Some(LocalBinding::mk(cell.mode, Some(Object(obj)))))),
            Some(_) => if web {{
                match f {{
                    HoistFunction(_) => match env.set_mutable_binding(x, Object(obj), {replace}) {{
                        Ok(next) => Some(next),
                        Err(_) => None,
                    }},
                    _ => None,
                }}
            }} else {{ None }},
        }}
    {{
        rw(initialize, env.observed(x, _, hit));
        match cell {{
            LocalBinding::mk(_, None) => Refl(),
            LocalBinding::mk(_, Some(_)) => Refl(),
        }}
    }}

    theorem esmeta_block_step<S>(ctx: Context<S>, p: Part::Node, s: State<S>):
        enter(ctx, ctx.private_env, p, s) = match reserve(Part::bindings(p), Part::constant(p), ctx.web, s.env) {{
            None => None,
            Some(local) => match Part::wrap(p) {{
                DeclareHoistable(f) => match Part::bindings(p) {{
                    [name] => {{
                        let obj := ctx.instantiate(f, ctx.handle, ctx.private_env, s.objects);
                        match initialize(local, name, Object(obj.fst), f, ctx.web) {{
                            Some(after) => Some(State::mk(after, obj.snd)),
                            None => None,
                        }}
                    }},
                    _ => None,
                }},
                _ => Some(State::mk(local, s.objects)),
            }},
        }}
    {{
        match p {{
            _ => Refl(),
        }}
    }}

    theorem esmeta_block<S>(ctx: Context<S>, body: Code, p: Part::Node, ds: List<Scope::Item>, s: State<S>):
        instantiate(ctx, body, s) = declarations(ctx, ctx.private_env, region(body).lexical.declarations, s)
        ∧ declarations(ctx, ctx.private_env, [], s) = Some(s)
        ∧ declarations(ctx, ctx.private_env, [Inner(p), ..ds], s) =
            match enter(ctx, ctx.private_env, p, s) {{
                Some(next) => declarations(ctx, ctx.private_env, ds, next),
                None => None,
            }}
    {{ ⟨Refl(), Refl(), Refl()⟩ }}
}}"""
