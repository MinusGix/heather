"""Read a bounded index and a list whose length may change after a call."""
from dataclasses import dataclass
import re

from references import Reader
from source import VISIT_HEADERS


@dataclass(frozen=True)
class Loop:
    owner: str
    arguments: tuple[str, ...]

    def emit(self):
        name = self.owner.lower()
        key = "key" if "key" in self.arguments else "_"
        payload = "item" if "item" in self.arguments else "_"
        args = ", ".join(self.arguments)
        return f"""fn Keyed::{name}_for_each<S>(
    rt: Keyed<S>,
    receiver, callback: Value,
    s: Collections<S>,
    this_arg: Value := Undefined,
) → Visit::Walk<S> {{
    let (check, after) := rt.vm.ops.checked_slot(receiver, {self.owner}Data, rt.has_slot).run(s);
    let initial: Visit::Cursor<S> := match check {{
        Err(v) => Finished((Err(v), after)),
        Ok(id) => if callback.is_callable(rt.vm.has_call) {{
            Next(id, 0, after)
        }} else {{
            Finished(rt.vm.ops.error(TypeError).run(after))
        }},
    }};
    apply Visit::Walk::mk(initial);
    λ cursor => match cursor {{
        Finished(out) => ORet(out),
        Next(id, index, h) => match h.{name}s(id).get(index) {{
            None => ORet((Ok(Undefined), h)),
            Some(Vacant) => OTau(Next(id, Succ(index), h)),
            Some(Live({key}, {payload})) => {{
                let req := Visit::Request::mk(callback, this_arg, [{args}], h);
                OVis(req, λ answer => match answer.fst {{
                    Err(_) => Finished(answer),
                    Ok(_) => Next(id, Succ(index), answer.snd),
                }})
            }},
        }},
    }}
}}"""


def read(rule):
    if rule.clause not in VISIT_HEADERS:
        raise ValueError("expected collection iteration")
    r = Reader(rule)
    owner = rule.name.split(".")[0]
    callback, this_arg = r.names["_callback_"], r.names["_thisArg_"]
    receiver = r.bind("the *this* value")
    r.expect(f"Perform ? RequireInternalSlot({receiver}, [[{owner}Data]]).")
    r.expect(f"If IsCallable({callback}) is *false*, throw a *TypeError* exception.")
    rows = r.bind(f"{receiver}.[[{owner}Data]]")
    length = f"the number of elements in {rows}"
    count = r.bind(length)
    index = r.bind("0")
    r.expect(f"Repeat, while {index} &lt; {count},")
    item = r.bind(f"{rows}[{index}]", 1)
    r.expect(f"Set {index} to {index} + 1.", 1)
    key = item if owner == "Set" else item + ".[[Key]]"
    fields = {receiver: "receiver", key: "key"}
    if owner == "Map":
        fields[item + ".[[Value]]"] = "item"
    r.expect(f"If {key} is not ~empty~, then", 1)
    prefix = f"Perform ? Call({callback}, {this_arg}, « "
    actual, = r.match(re.escape(prefix) + r"(.+) »\)\.", 2)
    args = actual.split(", ")
    if len(args) != 3 or any(a not in fields for a in args):
        raise ValueError("expected three live iteration arguments")
    r.expect(f"NOTE: The number of elements in {rows} may have increased during execution of {callback}.", 2)
    # One index lookup per iteration implements both bounds checks:
    # holes do not change the list, and a successful call resumes from
    # its returned heap. Never iterate over a snapshot of the entry list.
    r.expect(f"Set {count} to {length}.", 2)
    r.expect("Return *undefined*.")
    r.finish()
    return Loop(owner, tuple(fields[a] for a in args))
