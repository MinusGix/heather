"""Instantiate the two C-order proofs and the caller's postcondition."""

from field_checks import refuses
from k1 import require
from record_client import image, scope
from record_proof import PREFIX

IMPORTS = """import self::comparison;
import self::objects;
import examples::c::queue::initialized;
import examples::c::queue::empty_links;
import examples::c::record::transfer;
import examples::c::tactic::dispatch;
import examples::c::tactic::effect;
import examples::c::tactic::rights;
import std::core::option;
import std::data::list::list;
import x86::Thread::View::{ View };
"""


def target(key):
    return "Object::Target::" + {"lp64": "sysv", "llp64": "windows"}[key]


def source(key):
    t = target(key)
    return f"""namespace {PREFIX}{key.upper()} {{
    theorem old_links: Links::Queue::SelfLinked(model, Old::Expanded::file) {{
        λ a => by c_named(old.signature_of(declared), loads(a).left)
    }}

    theorem new_links: Links::Queue::SelfLinked(model, New::Expanded::file) {{
        λ a => revision.certified(old_links(a))
    }}

    theorem original: Links::Queue::Initializer(model, Old::Expanded::file) {{
        λ a => by c_implements(loads(a).left)
    }}

    theorem edited: Links::Queue::Initializer(model, New::Expanded::file) {{
        λ a => by c_implements(loads(a).right)
    }}

    theorem arg(s: Store::Space, map: Object::Transfer::Layout(s), a: Args, v: View,
        q: {t}.first(v) = map.at(a.base(b"q"))):
        Call::Input::Arguments(map, interface, a, {t}, v)
    {{
        ⟨q, Triv⟩
    }}
}}"""


def instance(s):
    t = target(s.model)
    return f"""namespace {scope(s)} {{
    fn selected → Call::Image {{
        {image(s)}
    }}

    theorem old_dispatch(a: Args, v: View):
        Named::Dispatch({t}, Old::Expanded::file, selected, old_file.machine.code.lines,
            a, b"q", Links::Queue::empty_links(a), v, observed.events(v))
    {{
        by c_dispatch(old_file, old_links(a), observed.requests(v))
    }}

    theorem old_call: Links::Queue::ByName({t}, Old::Expanded::file, selected) {{
        λ own v s a m map start live q =>
            old_dispatch(a, v, s, map, interface, old.signature_of(declared), arg(s, map, a, v, q)).returns(own, m, start, live, Triv)
    }}

    theorem new_dispatch(a: Args, v: View):
        Named::Dispatch({t}, New::Expanded::file, selected, new_file.machine.code.lines,
            a, b"q", Links::Queue::empty_links(a), v, observed.events(v))
    {{
        by c_dispatch(new_file, new_links(a), observed.requests(v))
    }}

    theorem new_call: Links::Queue::ByName({t}, New::Expanded::file, selected) {{
        λ own v s a m map start live q =>
            new_dispatch(a, v, s, map, interface, new.signature_of(declared), arg(s, map, a, v, q)).returns(own, m, start, live, Triv)
    }}

    theorem inspect_before(a: Args, v: View):
        Named::Inspected(old_file, a, b"q", Links::Queue::empty_links(a), {t}.first(v), v, observed.events(v))
    {{
        by c_inspect(old_file, old_links(a), observed.requests(v))
    }}

    theorem inspect_after(a: Args, v: View):
        Named::Inspected(new_file, a, b"q", Links::Queue::empty_links(a), {t}.first(v), v, observed.events(v))
    {{
        by c_inspect(new_file, new_links(a), observed.requests(v))
    }}

    theorem within(v: View):
        Object::Effect::Confined(Links::Queue::node({t}, v), v, Object::Effect::{s.label}::body(v))
    {{
        by c_footprint
    }}

    theorem before_with(run: Program::Rule(Object::{s.original}::lines)):
        Links::Queue::Returns({t}, Old::Expanded::file, selected)
    {{
        Links::Queue::Initializer::compiled(original, old_with(run), arg, within)
    }}

    theorem after_with(run: Program::Rule(Object::{s.original}::lines)):
        Links::Queue::Returns({t}, New::Expanded::file, selected)
    {{
        Links::Queue::Initializer::compiled(edited, new_with(run), arg, within)
    }}

    theorem before: Links::Queue::Returns({t}, Old::Expanded::file, selected) {{
        before_with(Program::rule(Object::{s.original}::lines))
    }}

    theorem after: Links::Queue::Returns({t}, New::Expanded::file, selected) {{
        after_with(Program::rule(Object::{s.original}::lines))
    }}
}}"""


def proof(models, samples):
    require({s.model for s in samples} == set(models), "missing queue object")
    parts = [IMPORTS]
    roots = ["C::Source::Links::Queue::Initializer::compiled"]
    for key in models:
        parts.append(source(key))
        roots.extend(PREFIX + key.upper() + "::" + name for name in ("original", "edited", "arg", "old_links", "new_links"))
    for s in samples:
        parts.append(instance(s))
        roots.append(scope(s) + "::within")
        names = ("before_with", "after_with", "before", "after", "old_call", "new_call",
                 "old_dispatch", "new_dispatch", "inspect_before", "inspect_after")
        roots.extend(scope(s) + "::" + key for key in names)
    return "\n\n".join(parts) + "\n", roots


def wrong_links(key):
    """Same bytes, with three false postconditions on the real initializer."""
    yield f"""namespace {PREFIX}{key.upper()} {{"""
    for label, field, ty, val in [
            ("null", "next", "uv__queue", "None"),
            ("twice", "prev", "uv__queue", 'Some(a.base(b"q"))'),
            ("type", "next", "void", 'Some(a.base(b"q"))')]:
        yield f"""
    theorem {label}_{key}(a: Args): Named::Certified(model, Old::Expanded::file, a, b"q", [
        (b"q->prev", Named::Change::set(Init::Input::pointer(b"uv__queue", Some(a.base(b"q"))))),
        (b"q->{field}", Named::Change::set(Init::Input::pointer(b"{ty}", {val})))])
    {{
        by c_named(old.signature_of(declared), loads(a).left)
    }}
"""
    yield "}"


def controls(out, models, samples):
    parts = ["import self::client;", IMPORTS]
    goals, expected = [], []
    for key in models:
        t = target(key)
        parts.extend(wrong_links(key))
        goals.extend(label + "_" + key for label in ("null", "twice", "type"))
        expected.extend(["there is no instance"] * 3)
        goals.extend(["duplicate_" + key, "unbound_" + key])
        expected.extend(["there is no instance", "type mismatch"])
        parts.append(f"""namespace {PREFIX}{key.upper()} {{
    theorem duplicate_{key}(a: Args): Assigns(model, New::Expanded::file, a,
        [Store::Writes::ptr(Store::offset(a.base(b"q"), 0), Some(a.base(b"q"))),
         Store::Writes::ptr(Store::offset(a.base(b"q"), 0), Some(a.base(b"q")))]) {{
        by c_implements(loads(a).right)
    }}

    theorem unbound_{key}(s: Store::Space, map: Object::Transfer::Layout(s), a: Args, v: View,
        q: {t}.first(v) = map.at(a.base(b"not_q"))):
        Call::Input::Arguments(map, interface, a, {t}, v)
    {{
        ⟨q, Triv⟩
    }}
}}""")
    for s in samples:
        test = "moved_" + s.label
        goals.append(test)
        expected.append("type mismatch")
        parts.append(f"""namespace {scope(s)} {{
    theorem {test}: Links::Queue::Returns({target(s.model)}, Old::Expanded::file, {image(s, skip=1)}) {{
        before
    }}
}}""")
    errors = refuses(out / "wrong_client.hthr", "\n\n".join(parts) + "\n", goals, marker="c_implements")
    for hint, error in zip(expected, errors, strict=True):
        require(hint in error, error)
    print("  rejected", len(goals), "incorrect effect, argument and entry claims", flush=True)
    return goals
