"""Instantiate the two C-order proofs and the caller's postcondition."""

from field_checks import refuses
from k1 import require
from record_proof import PREFIX

IMPORTS = """import self::comparison;
import self::objects;
import examples::c::queue::initialized;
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


def image(s, skip=0):
    return (f'Call::Image::mk(Object::Lift::{s.label}::object, {s.row["offset"] + skip}, '
            f'{s.row["length"]}, Object::{s.original}::features)')


def scope(s):
    return PREFIX + s.model.upper() + "::" + s.label


def instance(s):
    t = target(s.model)
    return f"""namespace {scope(s)} {{
    fn selected → Call::Image {{
        {image(s)}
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
        roots.extend(PREFIX + key.upper() + "::" + name for name in ("original", "edited", "arg"))
    for s in samples:
        parts.append(instance(s))
        roots.append(scope(s) + "::within")
        if s.readers and s.directory:
            roots.extend(scope(s) + "::" + key for key in ("before_with", "after_with"))
    return "\n\n".join(parts) + "\n", roots


def controls(out, models, samples):
    parts = ["import self::client;", IMPORTS]
    goals, expected = [], []
    for key in models:
        t = target(key)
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
