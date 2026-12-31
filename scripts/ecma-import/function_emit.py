"""Emit the public property writes and the edition-specific internal name policy."""
from source import SET_LENGTH


def flags(d):
    return ", ".join((d.writable, d.enumerable, d.configurable))


def decoration(plan, prefix):
    if plan.draft:
        return f"""        match prefix {{
            None => Some(Label::mk(name, write(slot, name))),
            Some(p) => {prefix}prefixed(p, name).map(λ full => {{
                let initial := match legacy {{
                    None => full,
                    Some(use_prefix) => if use_prefix {{ full }} else {{ name }},
                }};
                Label::mk(full, write(slot, initial))
            }}),
        }}"""
    return f"""        let first := write(slot, name);
        match prefix {{
            None => Some(Label::mk(name, first)),
            Some(p) => {prefix}prefixed(p, name).map(λ full => {{
                let update: S → S := if overwrite {{ λ s => write(slot, full, first(s)) }} else {{ first }};
                Label::mk(full, update)
            }}),
        }}"""


def definition(clause, plan, prefix=""):
    if clause == SET_LENGTH:
        bits = flags(plan)
        return f"""namespace FunctionInfo {{
    fn {prefix}as_number(input: Length) → JSNumber {{
        match input {{
            Arity(n) => SafeInteger::from_integer(OfNat(n)),
            UnboundedArity => Inf(false, ()),
        }}
    }}

    fn {prefix}set_length<S>(ops: PropertyOps<S>, obj: ℕ, input: Length, method: DefineMethod<S, Bool>) → Eval<S, Unit> {{
        let desc := attribute(Number({prefix}as_number(input)), {bits});
        ops.define_property_or_throw(obj, length_key, desc, method)
    }}
}}"""
    bits = flags(plan.descriptor)
    policy, flag = ("legacy: Option<Bool>", "legacy") if plan.draft else ("overwrite: Bool", "overwrite")
    return f"""namespace FunctionInfo {{
    fn {prefix}bracket(text: JSString) → Option<JSString> {{
        JSString::pack([CodeUnit::literal({plan.left}), ..text.value] ++ [CodeUnit::literal({plan.right})])
    }}

    fn {prefix}spelling(descriptions: Descriptions, input: Name) → Option<JSString> {{
        match input {{
            PublicName(SymbolKey(id)) => match descriptions(id) {{
                None => Some(JSString::units([])),
                Some(text) => {prefix}bracket(text),
            }},
            PrivateLabel(key) => Some(key.description),
            PublicName(StringKey(text)) => Some(text),
        }}
    }}

    fn {prefix}prefixed(prefix, name: JSString) → Option<JSString> {{
        JSString::pack(prefix.value ++ [CodeUnit::literal(32), ..name.value])
    }}

    fn {prefix}decorate<S>(slot: Initial<S>, name: JSString, prefix: Option<JSString>, {policy}) → Option<Label<S>> {{
{decoration(plan, prefix)}
    }}

    fn {prefix}label<S>(
        descriptions: Descriptions,
        input: Name,
        slot: Initial<S>,
        prefix: Option<JSString>,
        {policy},
    ) → Option<Label<S>> {{
        let name <- {prefix}spelling(descriptions, input);
        {prefix}decorate(slot, name, prefix, {flag})
    }}

    fn {prefix}set_name<S>(
        ops: PropertyOps<S>,
        obj: ℕ,
        input: Name,
        prefix: Option<JSString>,
        descriptions: Descriptions,
        slot: Initial<S>,
        {policy},
        method: DefineMethod<S, Bool>,
    ) → Option<Eval<S, Unit>> {{
        let plan <- {prefix}label(descriptions, input, slot, prefix, {flag});
        let desc := attribute(Str(plan.name), {bits});
        Some(Eval::modify(plan.update).bind(λ _ => ops.define_property_or_throw(obj, name_key, desc, method)))
    }}
}}"""


LENGTH = """namespace FunctionInfo {
    theorem compare_set_length<S>(ops: PropertyOps<S>, obj: ℕ, input: Length, method: DefineMethod<S, Bool>):
        candidate_set_length(ops, obj, input, method) = set_length(ops, obj, input, method)
    {
        Refl()
    }
}"""


RELEASE = """namespace FunctionInfo {
    theorem compare_set_name<S>(
        ops: PropertyOps<S>, obj: ℕ, input: Name, prefix: Option<JSString>,
        d: Descriptions, slot: Initial<S>, b: Bool, method: DefineMethod<S, Bool>,
    ):
        candidate_set_name(ops, obj, input, prefix, d, slot, b, method) =
        set_name(ops, obj, input, prefix, d, slot, b, method)
    {
        Refl()
    }
}"""


# In a draft comparison, None selects the default. A present bit supplies
# the implementation-defined legacy choice for this particular invocation.
DRAFT = """namespace FunctionInfo {
    fn corresponding(legacy: Option<Bool>) → Bool {
        match legacy {
            None => true,
            Some(use_prefix) => use_prefix,
        }
    }

    theorem compare_set_name<S>(
        ops: PropertyOps<S>, obj: ℕ, input: Name, prefix: Option<JSString>,
        descriptions: Descriptions, slot: Initial<S>, legacy: Option<Bool>, method: DefineMethod<S, Bool>,
        s: S, ok: Replaces(slot),
    ):
        candidate_set_name(ops,obj,input,prefix,descriptions,slot,legacy,method).map(λ act => act.run(s)) =
        set_name(ops,obj,input,prefix,descriptions,slot,corresponding(legacy),method).map(λ act => act.run(s))
    {
        rw(candidate_set_name, set_name, candidate_label, label);
        have raw: candidate_spelling(descriptions,input) = spelling(descriptions,input) := Refl();
        rw(raw);
        match spelling(descriptions,input) {
            None => Refl(),
            Some(name) => match prefix {
                None => Refl(),
                Some(p) => {
                    rw(Option::bind, candidate_decorate, decorate);
                    have full: candidate_prefixed(p,name) = prefixed(p,name) := Refl();
                    rw(full);
                    match prefixed(p,name) {
                        None => Refl(),
                        Some(text) => match legacy {
                            None => { rw(Option::map, Eval::bind, Eval::modify, corresponding, ok(name,text,s)); Refl() },
                            Some(use_prefix) => match use_prefix {
                                false => Refl(),
                                true => { rw(Option::map, Eval::bind, Eval::modify, corresponding, ok(name,text,s)); Refl() },
                            },
                        },
                    }
                },
            },
        }
    }
}"""


def compare(rule, plan):
    proof = LENGTH if rule.clause == SET_LENGTH else (DRAFT if plan.draft else RELEASE)
    return f"// {rule.label}\n{definition(rule.clause, plan, 'candidate_')}\n\n{proof}"
