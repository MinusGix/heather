"""Independent obligations for ESMeta's three Array algorithms.

Keep the new length, old descriptor and numeric key separate. ESMeta
leaves one copy as prose and calls the integral old length a Number.
The stronger bound is checked by the ecmarkup reader and proved for
the ordinary length cell. No call to the ecmarkup parser or emitter.
"""
from source import ARRAY_CREATE, ARRAY_DEFINE, ARRAY_SET_LENGTH
from structured import require
from tree_patterns import (FALSE, TRUE, Choice, assign, binary, bit, compound, field, guard, let, method,
                           node, op, pair, predicate, project, read, ref, returns, steps, throw, variable)


LENGTH = node("StringLiteral", s="length", form=node("SyntaxLiteral"))
COPY = "Let _newLenDesc_ be a copy of _Desc_."
NOTE = "Setting the [[Writable]] attribute to *false* is deferred in case any elements cannot be deleted."


def plus_one(n):
    return node("BinaryExpression", left=n, op=node("Add"), right=node("NumberLiteral", double=1.0))


def missing(name, prop):
    return node("HasFieldCondition", ref=ref(name), negation=True, field=[field(prop)], form=node("Field"), tyOpt=None)


def descriptor(**fields):
    return node("RecordExpression", tname="PropertyDescriptor", fields=[[field(k), v] for k, v in fields.items()],
                form=node("SyntaxLiteral", prefix=None))


def define(desc, key=LENGTH, marker="!"):
    return op(marker + " OrdinaryDefineOwnProperty", read("A"), key, desc)


def perform(desc):
    return node("PerformStep", expr=define(desc))


def assertion(left, right, negative=False):
    return node("AssertStep", cond=pair(left, right, negative))


def old(desc, size):
    return (let(desc, op("OrdinaryGetOwnProperty", read("A"), LENGTH)),
            assertion(read(desc), node("UndefinedLiteral"), True),
            assertion(op("IsDataDescriptor", read(desc)), TRUE),
            assertion(read(desc, "Configurable"), FALSE),
            let(size, read(desc, "Value")))


def allocation():
    n, proto = read("length"), read("proto")
    upper = node("ExponentiationExpression", base=node("DecimalMathValueLiteral", n=2),
                 power=node("DecimalMathValueLiteral", n=32))
    cap = node("BinaryExpression", left=upper, op=node("Sub"), right=node("DecimalMathValueLiteral", n=1))
    intrinsic = node("IntrinsicExpression", intr=node("Intrinsic", base="Array", props=["prototype"]))
    slots = node("ListExpression", form=node("LiteralSyntax", entries=[field("Prototype"), field("Extensible")]))
    value = node("ConversionExpression", op=node("ToNumber"), expr=n, form=node("SyntaxLiteral"))
    return steps(
        guard(binary(n, "GreaterThan", cap), throw("error")),
        guard(predicate(proto, "Present", True), assign("proto", intrinsic)),
        let("A", op("MakeBasicObject", slots)),
        assign("A", proto, "Prototype"),
        node("SetAsStep", ref=ref("A", "DefineOwnProperty"), verb="specified", id=ARRAY_DEFINE),
        perform(descriptor(Value=value, Writable=bit("writable"), Enumerable=bit("enumerable"),
                           Configurable=bit("configurable"))),
        returns(read("A")),
    )


def indexed():
    k, d, length = read("P"), read("Desc"), "lengthDesc"
    extends = binary(read("index"), "GreaterThanEqual", read("length"))
    succeeded = read("succeeded")
    return steps(
        guard(pair(k, LENGTH), returns(op("? ArraySetLength", read("A"), d))),
        guard(predicate(k, "ArrayIndex"), steps(
            *old(length, "length"),
            node("AssertStep", cond=node("TypeCheckCondition", expr=read("length"), negation=False, ty=["a Number"])),
            let("index", op("! ToUint32", k)),
            guard(compound(extends, "And", pair(read(length, "Writable"), FALSE)), returns(bit("locked"))),
            let("succeeded", define(d, k)),
            guard(pair(succeeded, FALSE), returns(bit("rejected"))),
            guard(extends, steps(
                assign(length, plus_one(read("index")), "Value"),
                assign("succeeded", define(read(length))),
                assertion(succeeded, TRUE),
            )),
            returns(bit("success")),
        )),
        returns(define(d, k, "?")),
    )


def resizing():
    d, edit = read("Desc"), "newLenDesc"
    size = read("newLen")
    locked = pair(read("newWritable"), FALSE)
    position = op("! ToUint32", read("P"))
    eligible = compound(predicate(read("P"), "ArrayIndex"), "And", binary(position, "GreaterThanEqual", size))
    attempt = steps(
        let("deleteSucceeded", method("!", "A", "Delete", read("P"))),
        guard(pair(read("deleteSucceeded"), FALSE), steps(
            assign(edit, plus_one(position), "Value"),
            guard(locked, assign(edit, FALSE, "Writable")),
            perform(read(edit)),
            returns(bit("failed")),
        )),
    )
    return steps(
        guard(missing("Desc", "Value"), steps(returns(define(d)))),
        node("YetStep", expr=node("YetExpression", str=COPY, block=None)),
        let("newLen", op("? ToUint32", read("Desc", "Value"))),
        let("numberLen", op("? ToNumber", read("Desc", "Value"))),
        guard(pair(op("SameValueZero", size, read("numberLen")), bit("mismatch")), throw("error")),
        assign(edit, size, "Value"),
        *old("oldLenDesc", "oldLen"),
        guard(binary(size, "GreaterThanEqual", read("oldLen")), steps(returns(define(read(edit))))),
        guard(pair(read("oldLenDesc", "Writable"), FALSE), returns(FALSE)),
        guard(compound(missing(edit, "Writable"), "Or", pair(read(edit, "Writable"), TRUE)),
              steps(let("newWritable", TRUE)),
              steps(node("NoteStep", note=NOTE), let("newWritable", FALSE), assign(edit, TRUE, "Writable"))),
        let("succeeded", define(read(edit))),
        guard(pair(read("succeeded"), FALSE), returns(FALSE)),
        node("ForEachOwnPropertyKeyStep", key=variable("P"), obj=variable("A"), cond=eligible,
             ascending=Choice("order", ((True, ""), (False, ".rev()"))), order=node("NumericIndexOrder"), body=attempt),
        guard(locked, steps(
            assign("succeeded", define(descriptor(Writable=FALSE))),
            assertion(read("succeeded"), TRUE),
        )),
        returns(TRUE),
        anchors={2: "step-arraysetlength-newlen", 3: "step-arraysetlength-numberlen"},
    )


def read_tree(rule, body, prose):
    require(prose == ([COPY] if rule.clause == ARRAY_SET_LENGTH else []), "unexpected unparsed array step")
    handlers = {ARRAY_CREATE: allocation, ARRAY_DEFINE: indexed, ARRAY_SET_LENGTH: resizing}
    return project(body, handlers[rule.clause]())


def creation_laws(error, writable, enumerable, configurable):
    return f"""theorem ESMeta::array_create<X>(
    ops: PropertyOps<JSArray::Heap<X>>, intrinsic, n: ℕ, parent: Option<ℕ>,
): JSArray::create(ops, intrinsic, n, parent) =
    if JSSize::maximum(32).value < n {{
        ops.error({error})
    }} else {{
        let target := parent.unwrap_or(intrinsic);
        let layout := OrdinaryLayout::mk([PrototypeName, ExtensibleName],
            JSArray::prototype_present, JSArray::extensible_present);
        let empty := layout.make_basic_object();
        let id <- JSArray::publish(empty.set(PrototypeName, Data(Object(target))));
        let d := DataProperty(Number(JSArray::num(n)), {writable}, {enumerable}, {configurable});
        let _ <- KeyLog::define(id, JSArray::length, d.describe());
        Eval::pure(id)
    }}
{{
    Refl()
}}"""


def index_laws(locked, rejected, success):
    return f"""theorem ESMeta::array_entry<X>(
    vm: Calls<KeyLog<X>>, sym: ℕ, p: NumericText::Policy, a: ℕ, k: PropertyKey, d: PropertyDescriptor,
): JSArray::define(vm, sym, p, a, k, d) =
    if k == JSArray::length {{
        JSArray::set_length(vm, sym, p, a, d)
    }} else {{
        match k.array_index() {{
            None => KeyLog::define(a, k, d).map(λ x => Some(x)),
            Some(i) => JSArray::indexed(a, k, d, i),
        }}
    }}
{{
    Refl()
}}

fn ESMeta::array_indexed<X>(a: ℕ, k: PropertyKey, d: PropertyDescriptor, i: ℕ) → Eval<KeyLog<X>, Option<Bool>> {{
        let cell <- KeyLog::lookup(a, JSArray::length);
        match JSArray::header(cell) {{
            Some(h) => if Nat::le_bool(h.size, i) && ! h.writable {{
                Eval::pure(Some({locked}))
            }} else {{
                JSArray::store_index(a, i, k, d, h.writable, Nat::le_bool(h.size, i))
            }},
            None => Eval::pure(None),
        }}
}}

theorem ESMeta::array_indexed_agrees<X>: @JSArray::indexed(X) = @ESMeta::array_indexed(X) {{
    Refl()
}}

theorem ESMeta::array_stored<X>(a, i: ℕ, k: PropertyKey, d: PropertyDescriptor, w, extends: Bool):
    JSArray::store_index<X>(a, i, k, d, w, extends) = {{
        let accepted <- KeyLog::define(a, k, d);
        match accepted {{
            false => Eval::pure(Some({rejected})),
            true => if extends {{
                let next := JSArray::cell(Succ(i), w).describe();
                let ok <- KeyLog::define(a, JSArray::length, next);
                Eval::pure(if ok {{ Some({success}) }} else {{ None }})
            }} else {{
                Eval::pure(Some({success}))
            }},
        }}
    }}
{{
    Refl()
}}"""


def resize_laws(mismatch, error, order, failed):
    return f"""fn ESMeta::array_length<X>(
    vm: Calls<KeyLog<X>>, sym: ℕ, p: NumericText::Policy, a: ℕ, d: PropertyDescriptor,
) → Eval<KeyLog<X>, Option<Bool>> {{
    match d.value() {{
        None => KeyLog::define(a, JSArray::length, d).map(λ x => Some(x)),
        Some(v) => JSArray::convert(vm, sym, p, a, d, v),
    }}
}}

theorem ESMeta::array_length_agrees<X>: @JSArray::set_length(X) = @ESMeta::array_length(X) {{
    Refl()
}}

theorem ESMeta::array_conversion<X>(
    vm: Calls<KeyLog<X>>, sym: ℕ, p: NumericText::Policy, a: ℕ, d: PropertyDescriptor, v: Value,
): JSArray::convert(vm, sym, p, a, d, v) =
    vm.to_uint32(sym, p, v).bind(λ size => vm.to_number(sym, p, v).bind(JSArray::confirm(vm, a, d, size)))
{{
    Refl()
}}

theorem ESMeta::array_comparison<X>(
    vm: Calls<KeyLog<X>>, a: ℕ, d: PropertyDescriptor, size, num: JSNumber,
): JSArray::confirm(vm, a, d, size, num) =
    match Value::same_value_zero(Number(size), Number(num)) {{
        {mismatch} => vm.ops.error({error}),
        _ => JSArray::resize(λ f x args => vm.call(Object(f), x, Some(args)), a, d, size),
    }}
{{
    Refl()
}}

theorem ESMeta::array_resize<X>(hook: KeyLog::Hook<X>, a: ℕ, d: PropertyDescriptor, n: JSNumber):
    JSArray::resize(hook, a, d, n) = {{
        let cell <- KeyLog::lookup(a, JSArray::length);
        match JSArray::header(cell) {{
            Some(h) => if Nat::le_bool(h.size, JSArray::count(n)) {{
                KeyLog::define(a, JSArray::length, JSArray::change(d, n, d.writable())).map(λ x => Some(x))
            }} else if h.writable {{
                JSArray::shrink(hook, a, d, n)
            }} else {{
                Eval::pure(Some(false))
            }},
            None => Eval::pure(None),
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::array_shrink<X>(hook: KeyLog::Hook<X>, a: ℕ, d: PropertyDescriptor, n: JSNumber):
    JSArray::shrink(hook, a, d, n) = {{
        let change := JSArray::change(d, n, d.writable().map(λ _ => true));
        let accepted <- KeyLog::define(a, JSArray::length, change);
        if accepted {{
            let keys <- Eval::mk<KeyLog<X>, List<PropertyKey>>(λ st =>
                (Ok(KeyHistory::arrange(st.created(a)).filter(λ k => k.indexed() && JSArray::count(n) <= k.rank()){order}), st));
            let first <- JSArray::sweep(hook, a, keys);
            JSArray::finish(a, d, first)
        }} else {{
            Eval::pure(Some(false))
        }}
    }}
{{
    Refl()
}}

theorem ESMeta::array_erase<X>(hook: KeyLog::Hook<X>, a: ℕ, keys: List<PropertyKey>):
    JSArray::sweep(hook, a, keys) =
    match keys {{
        [] => Eval::pure(None),
        [k, ..rest] => {{
            let ok <- KeyLog::delete(hook, a, k);
            if ok {{ JSArray::sweep(hook, a, rest) }} else {{ Eval::pure(Some(k)) }}
        }},
    }}
{{
    match keys {{ _ => Refl(), }}
}}

theorem ESMeta::array_finish<X>(a: ℕ, d: PropertyDescriptor, stop: Option<PropertyKey>, s: KeyLog<X>):
    JSArray::finish(a, d, stop).run(s) =
    match stop {{
        Some(k) => {{
            let adjusted := JSArray::change(d, JSArray::num(Succ(k.rank())), d.writable());
            let _ <- KeyLog::define(a, JSArray::length, adjusted);
            Eval::pure(Some({failed}))
        }},
        None => if d.writable().unwrap_or(true) {{
            Eval::pure(Some(true))
        }} else {{
            let ok <- KeyLog::define(a, JSArray::length, JSArray::lock);
            Eval::pure(if ok {{ Some(true) }} else {{ None }})
        }},
    }}.run(s)
{{
    Refl()
}}"""


def witness(rule, body, prose):
    produce = {ARRAY_CREATE: creation_laws, ARRAY_DEFINE: index_laws, ARRAY_SET_LENGTH: resize_laws}
    return produce[rule.clause](**read_tree(rule, body, prose))
