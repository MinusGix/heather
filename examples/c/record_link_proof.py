"""Generate one proof for each triple of caller and callee builds."""

IMPORTS = """import self::chain;
import self::pairs;
import self::caller;
import self::images;
import self::relocated;
import examples::c::two_calls::built;
import examples::c::tactic::placed;
import examples::c::decode::block;
import std::data::list::list;
import x86::Thread::Path;
import x86::Thread::Placed;"""


def params(plan):
    key = plan.model.upper()
    abi = "sysv" if plan.model == "lp64" else "windows"
    return f"""    fn parameters({plan.bind}) → Named::Parameters(Object::Target::{abi},
        first({plan.first.args}), second({plan.use}))
    {{
        Named::Parameters::mk(_, _, First::{key}::old.signature_of(First::{key}::declared),
            Second::{key}::old.signature_of(Second::{key}::declared),
            λ s map v u args same moved => by c_forward_record(args, same, moved))
    }}"""


def edge(x):
    return f"Object::Reloc::Edge::mk({x.next}, {x.delta}, {x.dest}, {x.symbol}, {x.index})"


def routine(name, r):
    a, b = r.first.disp, r.last.disp
    return f"""    fn {name} → Object::TwoCalls::Routine {{
        Object::TwoCalls::Routine::mk(Object::TwoCalls::Form::{r.form}, {a}, {b},
            {edge(r.first)}, {edge(r.last)}, Refl(), Refl(),
            by c_site(bv({a}, 64), by c_forward), by c_tail_site(bv({b}, 64), by c_forward))
    }}

    theorem {name}_decoded: Code::RightWith([], {name}.form.code({name}.a, {name}.b)) {{
        by c_decode_block
    }}"""


def callee(plan, side, label):
    key = plan.model.upper()
    abi = "sysv" if plan.model == "lp64" else "windows"
    h = f"{side}::{key}::{label}::old_file"
    return f"""    theorem proof{label}: Forward::Callee(Object::Target::{abi}, bin{label},
        {side}::Old::Expanded::file, {side}::decls.signature.name)
    {{
        Forward::Callee::mk({h}, Refl(), Refl(), {h}.entry)
    }}"""


def block(plan, name, library, r, origin, left, right):
    caller = origin + "::caller"
    args = plan.first.args
    e = r.entry
    return f"""    namespace {name} {{
        fn text → Object::Fragment {{ {library}::section }}

        theorem placed: Object::TwoCalls::Placed({caller}, text, {e}, bin{left}.body(), bin{right}.body()) {{
            by c_placed({caller}_decoded)
        }}

        theorem linked({plan.bind}, same: {plan.same}):
            Named::Linked({caller}, text, {e}, first({args}), second({plan.use}),
                bin{left}, bin{right}, saved({args}), parameters({plan.use}))
        {{
            by c_linked(placed, chain({plan.use}, same), run{left}({args}), run{right}({plan.use}))
        }}

        theorem returned({plan.first.bind}):
            Forward::Executes(Outer::Expanded::file, Outer::label,
                Forward::outer(First::{plan.model.upper()}::interface, Outer::label),
                {caller}, text, {e}, first({args}), second({args}, argument(a)),
                bin{left}, bin{right}, saved({args}))
        {{
            calls({args}).execute_linked(linked({args}, argument(a), Refl()))
        }}

        theorem installed({plan.first.bind}):
            Forward::Installed({library}::object, Outer::Expanded::file, Outer::label,
                Forward::outer(First::{plan.model.upper()}::interface, Outer::label),
                {caller}, text, {e}, first({args}), second({args}, argument(a)),
                bin{left}, bin{right}, saved({args}))
        {{
            Forward::Installed::mk(First::decls.signature.name, Second::decls.signature.name,
                First::{plan.model.upper()}::old.defined_name, Second::{plan.model.upper()}::old.defined_name,
                {library}::intact, placed, returned({args}))
        }}

        theorem built({plan.first.bind}):
            Forward::Built({origin}::object, {library}::object, Outer::Expanded::file, Outer::label,
                Forward::outer(First::{plan.model.upper()}::interface, Outer::label),
                {caller}, text, {e}, first({args}), second({args}, argument(a)),
                bin{left}, bin{right}, saved({args}))
        {{
            installed({args}).build(First::{plan.model.upper()}::old.defined_name,
                Second::{plan.model.upper()}::old.defined_name, {origin}::original, proof{left}, proof{right})
        }}
    }}"""


def proof(plans, items, links, inputs):
    sections = [IMPORTS]
    roots = ["c_placed", "c_linked", "C::Source::Records::Forward::Returned::source"]
    for key, plan in plans.items():
        seen = set()
        body = [params(plan)]
        for model, i, _, r, left, right in items:
            if model != key:
                continue
            for side, obj in (("First", left), ("Second", right)):
                if obj not in seen:
                    seen.add(obj)
                    body.append(callee(plan, side, obj))
            name = f"Image{i}"
            body.append(block(plan, name, links[i], r, inputs[i], left, right))
            roots.extend(plan.name + "::" + name + "::" + result for result in ("linked", "returned", "installed", "built"))
        if seen:
            sections.append(f"namespace {plan.name} {{\n" + "\n\n".join(body) + "\n}")
    return "\n\n".join(sections) + "\n", roots
