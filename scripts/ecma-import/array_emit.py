"""Lower the checked array plans. None exposes a broken internal assertion.

The actual writes, including repair after a failed delete, pass through
the same ordinary descriptor validator. The proofs discharge the asserted
String conversions using the decimal spelling of each array index.
"""
from source import ARRAY_CREATE, ARRAY_DEFINE, ARRAY_SET_LENGTH
from structured import require


def signature(clause):
    params = ("vm: Calls<KeyLog<X>>", "symbol: ℕ", "policy: NumericText::Policy", "id: ℕ")
    desc = ("d: PropertyDescriptor",)
    action = "Eval<KeyLog<X>, Option<Bool>>"
    if clause == ARRAY_SET_LENGTH:
        return "set_length", params + desc, action
    if clause == ARRAY_DEFINE:
        return "define", params + ("key: PropertyKey",) + desc, action
    require(clause == ARRAY_CREATE, "unknown array operation")
    return ("create", ("ops: PropertyOps<JSArray::Heap<X>>", "default_proto: ℕ", "size: ℕ", "proto: Option<ℕ>"),
            "Eval<JSArray::Heap<X>, ℕ>")


def resize(head, plan, prefix):
    order = ".rev()" if plan.descending else ""
    return f"""fn JSArray::{prefix}pending(size: ℕ, keys: List<PropertyKey>) → List<PropertyKey> {{
    KeyHistory::arrange(keys).filter(λ k => k.indexed() && size <= k.rank()){order}
}}

fn JSArray::{prefix}sweep<X>(call: KeyLog::Hook<X>, id: ℕ, keys: List<PropertyKey>) → Eval<KeyLog<X>, Option<PropertyKey>> {{
    match keys {{
        [] => Eval::pure(None),
        [key, .._] with (rest) => {{
            let deleted <- KeyLog::delete(call, id, key);
            if deleted {{ rest }} else {{ Eval::pure(Some(key)) }}
        }},
    }}
}}

fn JSArray::{prefix}finish<X>(id: ℕ, d: PropertyDescriptor, blocked: Option<PropertyKey>) → Eval<KeyLog<X>, Option<Bool>> {{
    match blocked {{
        Some(k) => {{
            let repair := JSArray::change(d, JSArray::num(Succ(k.rank())), d.writable());
            let _ <- KeyLog::define(id, JSArray::length, repair);
            Eval::pure(Some({plan.failed}))
        }},
        None => if d.writable().unwrap_or(true) {{
            Eval::pure(Some(true))
        }} else {{
            let ok <- KeyLog::define(id, JSArray::length, JSArray::lock);
            Eval::pure(if ok {{ Some(true) }} else {{ None }})
        }},
    }}
}}

fn JSArray::{prefix}shrink<X>(
    call: KeyLog::Hook<X>,
    id: ℕ,
    d: PropertyDescriptor,
    n: JSNumber,
) → Eval<KeyLog<X>, Option<Bool>> {{
    let temp := JSArray::change(d, n, d.writable().map(λ _ => true));
    let ok <- KeyLog::define(id, JSArray::length, temp);
    if ok {{
        let keys <- Eval::mk<KeyLog<X>, List<PropertyKey>>(λ s =>
            (Ok(JSArray::{prefix}pending(JSArray::count(n), s.created(id))), s));
        let blocked <- JSArray::{prefix}sweep(call, id, keys);
        JSArray::{prefix}finish(id, d, blocked)
    }} else {{
        Eval::pure(Some(false))
    }}
}}

fn JSArray::{prefix}resize<X>(
    call: KeyLog::Hook<X>,
    id: ℕ,
    d: PropertyDescriptor,
    n: JSNumber,
) → Eval<KeyLog<X>, Option<Bool>> {{
    let current <- KeyLog::lookup(id, JSArray::length);
    match JSArray::header(current) {{
        None => Eval::pure(None),
        Some(old) => if Nat::le_bool(old.size, JSArray::count(n)) {{
            KeyLog::define(id, JSArray::length, JSArray::change(d, n, d.writable())).map(λ b => Some(b))
        }} else if old.writable {{
            JSArray::{prefix}shrink(call, id, d, n)
        }} else {{
            Eval::pure(Some(false))
        }},
    }}
}}

fn JSArray::{prefix}confirm<X>(
    vm: Calls<KeyLog<X>>,
    id: ℕ,
    d: PropertyDescriptor,
    n, check: JSNumber,
) → Eval<KeyLog<X>, Option<Bool>> {{
    match Value::same_value_zero(Number(n), Number(check)) {{
        {plan.mismatch} => vm.ops.error({plan.error}),
        _ => JSArray::{prefix}resize(λ f x args => vm.call(Object(f), x, Some(args)), id, d, n),
    }}
}}

fn JSArray::{prefix}convert<X>(
    vm: Calls<KeyLog<X>>,
    symbol: ℕ,
    policy: NumericText::Policy,
    id: ℕ,
    d: PropertyDescriptor,
    v: Value,
) → Eval<KeyLog<X>, Option<Bool>> {{
    let n <- vm.to_uint32(symbol, policy, v);
    vm.to_number(symbol, policy, v).bind(JSArray::{prefix}confirm(vm, id, d, n))
}}

{head} {{
    match d.value() {{
        None => KeyLog::define(id, JSArray::length, d).map(λ b => Some(b)),
        Some(v) => JSArray::{prefix}convert(vm, symbol, policy, id, d, v),
    }}
}}"""


def indexed(head, plan, prefix):
    return f"""fn JSArray::{prefix}store_index<X>(
    id, i: ℕ,
    key: PropertyKey,
    d: PropertyDescriptor,
    w, high: Bool,
) → Eval<KeyLog<X>, Option<Bool>> {{
    let ok <- KeyLog::define(id, key, d);
    match ok {{
        false => Eval::pure(Some({plan.rejected})),
        true => if high {{
            let update := JSArray::cell(Succ(i), w).describe();
            let grown <- KeyLog::define(id, JSArray::length, update);
            Eval::pure(if grown {{ Some({plan.success}) }} else {{ None }})
        }} else {{
            Eval::pure(Some({plan.success}))
        }},
    }}
}}

fn JSArray::{prefix}indexed<X>(id: ℕ, key: PropertyKey, d: PropertyDescriptor, i: ℕ) → Eval<KeyLog<X>, Option<Bool>> {{
    let current <- KeyLog::lookup(id, JSArray::length);
    match JSArray::header(current) {{
        None => Eval::pure(None),
        Some(old) => if Nat::le_bool(old.size, i) && ! old.writable {{
            Eval::pure(Some({plan.locked}))
        }} else {{
            JSArray::{prefix}store_index(id, i, key, d, old.writable, Nat::le_bool(old.size, i))
        }},
    }}
}}

{head} {{
    if key == JSArray::length {{
        JSArray::set_length(vm, symbol, policy, id, d)
    }} else {{
        match key.array_index() {{
            Some(i) => JSArray::{prefix}indexed(id, key, d, i),
            None => KeyLog::define(id, key, d).map(λ b => Some(b)),
        }}
    }}
}}"""


def create(head, plan):
    flags = f"{plan.writable}, {plan.enumerable}, {plan.configurable}"
    return f"""{head} {{
    if JSSize::maximum({plan.bits}).value < size {{
        ops.error({plan.error})
    }} else {{
        let parent := proto.unwrap_or(default_proto);
        let layout := OrdinaryLayout::mk([PrototypeName, ExtensibleName],
            JSArray::prototype_present, JSArray::extensible_present);
        let basic := layout.make_basic_object();
        let id <- JSArray::publish(basic.set(PrototypeName, Data(Object(parent))));
        let length := DataProperty(Number(JSArray::num(size)), {flags});
        let _ <- KeyLog::define(id, JSArray::length, length.describe());
        Eval::pure(id)
    }}
}}"""


def definition(clause, plan, prefix=""):
    name, params, result = signature(clause)
    args = ",\n    ".join(params)
    head = f"fn JSArray::{prefix}{name}<X>(\n    {args},\n) → {result}"
    if clause == ARRAY_SET_LENGTH:
        return resize(head, plan, prefix)
    if clause == ARRAY_DEFINE:
        return indexed(head, plan, prefix)
    return create(head, plan)


def compare(rule, plan):
    name, params, _ = signature(rule.clause)
    args = ", ".join(p.split(":")[0] for p in params)
    return f"""// {rule.label}
{definition(rule.clause, plan, "candidate_")}

theorem JSArray::compare_{name}<X>({', '.join(params)}):
    JSArray::candidate_{name}({args}) = JSArray::{name}({args})
{{
    Refl()
}}"""
