"""Translate synchronous Iterator Record operations.

Keep the iterator and its next method distinct. Track each saved
completion through its test, normal unwrapping and propagation. A
Return ? on a local variable never calls the producer a second time.
"""
from dataclasses import dataclass, field
import re

import iterator_schema as schema
from call_sites import calls, local_marker
from references import Reader, bit
from source import PARAMETER

RESULTS = {
    "OrdinaryObjectCreate": "Object", "CreateDataPropertyOrThrow": "Unused",
    "Get": "Value", "Call": "Value", "GetMethod": "Function|Undefined",
    "Completion": "Completion", "ToBoolean": "Boolean", "GetIteratorDirect": "Iterator",
    "IteratorNext": "Object", "IteratorComplete": "Boolean", "IteratorValue": "Value",
    "IteratorStep": "Object|Done", "IteratorClose": "Completion", "IteratorStepValue": "Value|Done",
}


@dataclass(frozen=True)
class Saved:
    # One-based source ordinals. Zero denotes the incoming parameter.
    # A ! is licensed by a test and a return on the throwing branch.
    name: str
    origins: tuple
    normal_from: tuple = ()


@dataclass(frozen=True)
class Plan:
    code: str
    after: dict = field(default_factory=dict)
    unwrap: dict = field(default_factory=dict)


def flag(r, record, depth):
    value, = r.match(re.escape(f"Set {record}.[[Done]] to ") + r"(\*(?:true|false)\*)\.", depth)
    return bit(value)


def saved(r, target, name):
    r.expect(f"If {name} is a throw completion, then")
    done = flag(r, target, 1)
    r.expect(f"Return ? {name}.", 1)
    r.expect(f"Set {name} to ! {name}.")
    return done


def property_name(r, prefix, suffix):
    key, = r.match(re.escape(prefix) + r'\*"([a-z][a-z0-9]*)"\*' + re.escape(suffix))
    return key


def completion(r):
    c = r.names["_completionRecord_"]
    r.expect(f"Assert: {c} is a Completion Record.")
    r.expect(f"Return {c}.")
    return Plan("""fn Completion::retain<A, E>(c: Result<A, E>) → Result<A, E> { c }

fn Iteration::capture<S, A>(action: Eval<S, A>) → Eval<S, Result<A, Value>> {
    apply Eval::mk;
    λ s => {
        let (result, after) := action.run(s);
        (Ok(Completion::retain(result)), after)
    }
}""")


def direct(r):
    obj = r.names["_obj_"]
    fn = r.bind(f'? Get({obj}, *"next"*)')
    rec, value = r.match("Let (" + PARAMETER.pattern + ") be " + re.escape(
        f"the Iterator Record {{ [[Iterator]]: {obj}, [[NextMethod]]: {fn}, [[Done]]: ")
        + r"(\*(?:true|false)\*) \}\.")
    if rec in r.bound:
        raise ValueError("expected a fresh iterator record")
    r.expect(f"Return {rec}.")
    return Plan(f"""fn Iteration::direct<S>(vm: Calls<S>, obj: ℕ) → Eval<S, Iteration::Record> {{
    let method <- vm.ops.get_object(obj, StringKey(JSString::ascii("next")));
    Eval::pure(Iteration::Record::mk(obj, method, {bit(value)}))
}}""")


def from_method(r):
    obj, fn = r.names["_obj_"], r.names["_method_"]
    it = r.bind(f"? Call({fn}, {obj})")
    r.expect(f"If {it} is not an Object, throw a *TypeError* exception.")
    r.expect(f"Return ? GetIteratorDirect({it}).")
    return Plan("""fn Iteration::from_method<S>(
    vm: Calls<S>,
    obj: Value,
    method: ℕ,
    callable: vm.has_call(method) = true,
) → Eval<S, Iteration::Record> {
    let it <- vm.call(Object(method), obj, None);
    match it {
        Object(id) => Iteration::direct(vm, id),
        _ => vm.ops.error(TypeError),
    }
}""", {2: {it: "Object"}})


def next_result(r):
    it, v = r.names["_iteratorRecord_"], r.names["_value_"]
    r.expect(f"If {v} is not present, then")
    call = f"Call({it}.[[NextMethod]], {it}.[[Iterator]]"
    result = r.bind(f"Completion({call}))", 1)
    r.expect("Else,")
    r.expect(f"Let {result} be Completion({call}, « {v} »)).", 1)
    thrown = saved(r, it, result)
    r.expect(f"If {result} is not an Object, then")
    invalid = flag(r, it, 1)
    r.expect("Throw a *TypeError* exception.", 1)
    r.expect(f"Return {result}.")
    return Plan(f"""namespace Iteration {{
    fn accept<S>(vm: Calls<S>, result: Result<Value, Value>) → Eval<Session<S>, ℕ> {{
        match result {{
            Err(e) => {{ <- mark({thrown}); resume(Err(e)) }},
            Ok(Object(id)) => Eval::pure(id),
            Ok(_) => {{ <- mark({invalid}); lift(vm.ops.error(TypeError)) }},
        }}
    }}

    fn next<S>(vm: Calls<S>, value: Option<Value>) → Eval<Session<S>, ℕ> {{
        let record <- current;
        let args := value.map(λ v => [v]);
        capture(lift(vm.call(record.method, Object(record.iterator), args))).bind(accept(vm))
    }}
}}""", unwrap={7: Saved(result, (2, 4)), 8: Saved(result, (2, 4), (5, 7))})


def complete(r):
    obj = r.names["_iteratorResult_"]
    key = property_name(r, f"Return ToBoolean(? Get({obj}, ", ")).")
    return Plan("""fn Iteration::complete<S>(vm: Calls<S>, host: Host, result: ℕ) → Eval<S, Bool> {
    vm.ops.get_object(result, StringKey(JSString::ascii("@key"))).map(host.to_boolean)
}""".replace("@key", key))


def value(r):
    obj = r.names["_iteratorResult_"]
    key = property_name(r, f"Return ? Get({obj}, ", ").")
    return Plan("""fn Iteration::value<S>(vm: Calls<S>, result: ℕ) → Eval<S, Value> {
    vm.ops.get_object(result, StringKey(JSString::ascii("@key")))
}""".replace("@key", key))


def step(r):
    it = r.names["_iteratorRecord_"]
    result = r.bind(f"? IteratorNext({it})")
    done = r.bind(f"Completion(IteratorComplete({result}))")
    thrown = saved(r, it, done)
    r.expect(f"If {done} is *true*, then")
    finished = flag(r, it, 1)
    r.expect("Return ~done~.", 1)
    r.expect(f"Return {result}.")
    return Plan(f"""namespace Iteration {{
    fn inspect<S>(result: ℕ, done: Result<Bool, Value>) → Eval<Session<S>, Option<ℕ>> {{
        match done {{
            Err(e) => {{ <- mark({thrown}); resume(Err(e)) }},
            Ok(true) => {{ <- mark({finished}); Eval::pure(None) }},
            Ok(false) => Eval::pure(Some(result)),
        }}
    }}

    fn step<S>(vm: Calls<S>, host: Host) → Eval<Session<S>, Option<ℕ>> {{
        let result <- next(vm, None);
        capture(lift(complete(vm, host, result))).bind(inspect(result))
    }}
}}""", {1: {result: "Object"}}, {5: Saved(done, (2,)), 6: Saved(done, (2,), (3, 5))})


def step_value(r):
    it = r.names["_iteratorRecord_"]
    result = r.bind(f"? IteratorStep({it})")
    r.expect(f"If {result} is ~done~, then")
    r.expect("Return ~done~.", 1)
    v = r.bind(f"Completion(IteratorValue({result}))")
    r.expect(f"If {v} is a throw completion, then")
    thrown = flag(r, it, 1)
    r.expect(f"Return ? {v}.")
    return Plan(f"""namespace Iteration {{
    fn receive<S>(read: Result<Value, Value>) → Eval<Session<S>, Option<Value>> {{
        match read {{
            Err(e) => {{ <- mark({thrown}); resume(Err(e)) }},
            Ok(v) => Eval::pure(Some(v)),
        }}
    }}

    fn step_value<S>(vm: Calls<S>, host: Host) → Eval<Session<S>, Option<Value>> {{
        let result <- step(vm, host);
        match result {{
            None => Eval::pure(None),
            Some(id) => capture(lift(value(vm, id))).bind(receive),
        }}
    }}
}}""", {3: {result: "Object"}}, {7: Saved(v, (4,))})


def close(r):
    rec, prior = r.names["_iteratorRecord_"], r.names["_completion_"]
    r.expect(f"Assert: {rec}.[[Iterator]] is an Object.")
    obj = r.bind(f"{rec}.[[Iterator]]")
    inner = r.bind(f'Completion(GetMethod({obj}, *"return"*))')
    r.expect(f"If {inner} is a normal completion, then")
    fn = r.bind(f"{inner}.[[Value]]", 1)
    r.expect(f"If {fn} is *undefined*, return ? {prior}.", 1)
    r.expect(f"Set {inner} to Completion(Call({fn}, {obj})).", 1)
    r.expect(f"If {prior} is a throw completion, return ? {prior}.")
    r.expect(f"If {inner} is a throw completion, return ? {inner}.")
    r.expect(f"If {inner}.[[Value]] is not an Object, throw a *TypeError* exception.")
    r.expect(f"Return ? {prior}.")
    return Plan("""namespace Iteration {
    fn combine<S, A>(vm: Calls<S>, prior: Result<A, Value>, inner: Result<Value, Value>) → Eval<S, A> {
        match prior {
            Err(e) => resume(Err(e)),
            Ok(a) => match inner {
                Err(e) => resume(Err(e)),
                Ok(Object(_)) => Eval::pure(a),
                Ok(_) => vm.ops.error(TypeError),
            },
        }
    }

    fn close_method<S, A>(
        vm: Calls<S>,
        it: Value,
        prior: Result<A, Value>,
        inner: Result<Option<ℕ>, Value>,
    ) → Eval<S, A> {
        match inner {
            Ok(None) => resume(prior),
            Ok(Some(id)) => capture(vm.call(Object(id), it, None)).bind(combine(vm, prior)),
            Err(e) => combine(vm, prior, Err(e)),
        }
    }

    fn close<S, A>(vm: Calls<S>, record: Record, prior: Result<A, Value>) → Eval<S, A> {
        let it := Object(record.iterator);
        capture(vm.get_method(it, StringKey(JSString::ascii("return")))).bind(close_method(vm, it, prior))
    }
}""", {2: {obj: "Object"}, 6: {fn: "Function"}},
                {6: Saved(prior, (0,)), 8: Saved(prior, (0,)), 9: Saved(inner, (3, 7)), 11: Saved(prior, (0,))})


def close_all(r):
    records, prior = r.names["_iters_"], r.names["_completion_"]
    it, = r.match("For each element (" + PARAMETER.pattern + ")" + re.escape(f" of {records}, in reverse List order, do"))
    if it in r.bound:
        raise ValueError("expected a fresh iterator binding")
    r.expect(f"Set {prior} to Completion(IteratorClose({it}, {prior})).", 1)
    r.expect(f"Return ? {prior}.")
    return Plan("""namespace Iteration {
    fn close_all<S, A>(vm: Calls<S>, records: List<Record>, prior: Result<A, Value>) → Eval<S, A> {
        match records {
            [] => resume(prior),
            [first, .._] with (later) => {
                let inner <- capture(later);
                close(vm, first, inner)
            },
        }
    }
}""", {1: {it: "Iterator"}}, {3: Saved(prior, (0, 2))})


def result_object(r):
    obj = r.bind("OrdinaryObjectCreate(%Object.prototype%)")
    start = f"Perform ! CreateDataPropertyOrThrow({obj}, "
    first = property_name(r, start, f", {r.names['_value_']}).")
    second = property_name(r, start, f", {r.names['_done_']}).")
    r.expect(f"Return {obj}.")
    return Plan(f"""fn Iteration::result_object<S>(
    factory: DescriptorFactory<S>,
    ops: PropertyOps<S>,
    value: Value,
    done: Bool,
) → Eval<S, ℕ> {{
    let obj <- factory.create(Some(factory.proto), None);
    <- factory.ordinary.create_or_throw(ops, obj, StringKey(JSString::ascii("{first}")), value);
    <- factory.ordinary.create_or_throw(ops, obj, StringKey(JSString::ascii("{second}")), Boolean(done));
    Eval::pure(obj)
}}""", {1: {obj: "Object"}})


def to_list(r):
    record = r.names["_iteratorRecord_"]
    xs = r.bind("a new empty List")
    r.expect("Repeat,")
    value = r.bind(f"? IteratorStepValue({record})", 1)
    r.expect(f"If {value} is ~done~, then", 1)
    r.expect(f"Return {xs}.", 2)
    r.expect(f"Append {value} to {xs}.", 1)
    return Plan("""namespace Iteration {
    fn to_list<S>(vm: Calls<S>, host: Host) → Collector<S> {
        apply Collector::mk([]);
        λ values => {
            let next <- step_value(vm, host);
            match next {
                None => Eval::pure(CompleteList(values)),
                Some(v) => Eval::pure(ExtendList(values ++ [v])),
            }
        }
    }
}""")


READERS = {
    schema.RESULT: result_object, schema.TO_LIST: to_list,
    schema.COMPLETION: completion, schema.DIRECT: direct, schema.FROM: from_method,
    schema.NEXT: next_result, schema.COMPLETE: complete, schema.VALUE: value,
    schema.STEP: step, schema.STEP_VALUE: step_value, schema.CLOSE: close, schema.CLOSE_ALL: close_all,
}


def check_links(rule, plan, *, parameter="_completion_", resumed=None):
    # The reader checks the control flow. Check the review links
    # against those exact bindings and the actual capture sites too.
    lines = rule.steps
    actual = {i: m for i, line in enumerate(lines, 1) if (m := local_marker(line))}
    if actual.keys() != plan.unwrap.keys():
        raise ValueError("wrong saved completion sites")
    for i, link in plan.unwrap.items():
        mark = actual[i]
        if (link.name != mark["name"] or bool(link.normal_from) != (mark["marker"] == "!")
                or not link.origins):
            raise ValueError("wrong saved completion or marker")
        for j in link.origins:
            if j == 0 and (link.name, parameter) in rule.parameters:
                continue
            if not 0 < j < i:
                raise ValueError("invalid saved completion origin")
            # A resume step binds the result returned by the suspended
            # computation. Its full syntax and scope are checked by the
            # generator reader before it supplies this binding.
            if resumed == (j, link.name):
                continue
            assignment = lines[j - 1].lstrip().removeprefix("1. ")
            if (not assignment.startswith((f"Let {link.name} be Completion(", f"Set {link.name} to Completion("))
                    or not any(c.captured for c in calls(assignment))):
                raise ValueError("origin does not save the stated result")
        if link.normal_from:
            test, exit_step = link.normal_from
            if (not max(link.origins) < test < exit_step < i
                    or not lines[test - 1].endswith(f"If {link.name} is a throw completion, then")
                    or not lines[exit_step - 1].endswith(f"Return ? {link.name}.")):
                raise ValueError("normal result needs the earlier throw test and return")


def read(rule):
    r = Reader(rule)
    plan = READERS[rule.clause](r)
    r.finish()
    check_links(rule, plan)
    return plan


# Rename just the local definitions of this clause. Imported calls in
# the candidate use their public versions, compared in their own turn.
INTERFACE = {
    schema.RESULT: ("result_object", "<S>(f: DescriptorFactory<S>, ops: PropertyOps<S>, v: Value, d: Bool)", "f, ops, v, d"),
    schema.TO_LIST: ("to_list", "<S>(vm: Calls<S>, h: Host)", "vm, h"),
    schema.COMPLETION: ("retain", "<A, E>(c: Result<A, E>)", "c"),
    schema.DIRECT: ("direct", "<S>(vm: Calls<S>, obj: ℕ)", "vm, obj"),
    schema.FROM: ("from_method", "<S>(vm: Calls<S>, x: Value, m: ℕ, ok: vm.has_call(m) = true)", "vm, x, m, ok"),
    schema.NEXT: ("next", "<S>(vm: Calls<S>, v: Option<Value>)", "vm, v"),
    schema.COMPLETE: ("complete", "<S>(vm: Calls<S>, h: Host, obj: ℕ)", "vm, h, obj"),
    schema.VALUE: ("value", "<S>(vm: Calls<S>, obj: ℕ)", "vm, obj"),
    schema.STEP: ("step", "<S>(vm: Calls<S>, h: Host)", "vm, h"),
    schema.STEP_VALUE: ("step_value", "<S>(vm: Calls<S>, h: Host)", "vm, h"),
    schema.CLOSE: ("close", "<S, A>(vm: Calls<S>, r: Iteration::Record, c: Result<A, Value>)", "vm, r, c"),
    schema.CLOSE_ALL: ("close_all", "<S, A>(vm: Calls<S>, rs: List<Iteration::Record>, c: Result<A, Value>)", "vm, rs, c"),
}


def compare(rule):
    code = read(rule).code
    name, signature, args = INTERFACE[rule.clause]
    ns = "Completion" if rule.clause == schema.COMPLETION else "Iteration"
    names = re.findall(r"\bfn (?:\w+::)?(\w+)<", code)
    candidate = re.sub(r"\b(" + "|".join(names) + r")(?=[(<])", r"candidate_\1", code)
    return candidate + f"""

theorem iterator_{name}_agrees{signature}:
    {ns}::candidate_{name}({args}) = {ns}::{name}({args})
{{
    Refl()
}}"""
