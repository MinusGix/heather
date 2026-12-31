"""Read the two [[Construct]] definitions and both prototype links."""
from dataclasses import dataclass
import re

from declarative import boolean
from references import Reader
from source import PARAMETER

METHODS = {"ecmascript": "ECMAScriptConstruct", "built-in": "BuiltinConstruct"}
KINDS = {"base": "BaseConstructor", "derived": "DerivedConstructor"}
EXPECTED = {"IsConstructor": "Boolean", "OrdinaryObjectCreate": "Object", "DefinePropertyOrThrow": "Unused"}
# The same variable-valued writable flag flows to both descriptors.
LINK = re.compile(r"PropertyDescriptor \{ \[\[Value\]\]: (" + PARAMETER.pattern + r"), "
                  r"\[\[Writable\]\]: (" + PARAMETER.pattern + r"), \[\[Enumerable\]\]: \*(true|false)\*, "
                  r"\[\[Configurable\]\]: \*(true|false)\* \}")


@dataclass(frozen=True)
class Plan:
    prior: str
    ordinary: str
    builtin: str
    kind: str
    default: str
    back: tuple[str, str]
    forward: tuple[str, str]


def method(r, obj):
    start = f'Set {obj}.[[Construct]] to the definition specified in <emu-xref href="#sec-'
    end = '-function-objects-construct-argumentslist-newtarget"></emu-xref>.'
    tag, = r.match(re.escape(start) + "(ecmascript|built-in)" + re.escape(end), 1)
    return METHODS[tag]


def define(r, target, key, value, writable, depth):
    start = f'Perform ! DefinePropertyOrThrow({target}, *"{key}"*, '
    got, flag, enumerable, configurable = r.match(re.escape(start) + LINK.pattern + r"\)\.", depth)
    if got != value or flag != writable:
        raise ValueError(f"wrong link or writability on {key}")
    return enumerable, configurable


def read(rule):
    r = Reader(rule)
    obj, flag, proto = (r.names[k] for k in ("_F_", "_writablePrototype_", "_prototype_"))
    r.expect(f"If {obj} is an ECMAScript function object, then")
    test = boolean(r, f"Assert: IsConstructor({obj}) is ", ".", 1)
    r.expect(f'Assert: {obj} is an extensible object that does not have a *"prototype"* own property.', 1)
    ordinary = method(r, obj)
    r.expect("Else,")
    builtin = method(r, obj)
    kind, = r.match(re.escape(f"Set {obj}.[[ConstructorKind]] to ") + r"~(base|derived)~\.")
    default = boolean(r, f"If {flag} is not present, set {flag} to ")
    r.expect(f"If {proto} is not present, then")
    r.expect(f"Set {proto} to OrdinaryObjectCreate(%Object.prototype%).", 1)
    back = define(r, proto, "constructor", obj, flag, 1)
    forward = define(r, obj, "prototype", proto, flag, 0)
    r.expect("Return ~unused~.")
    r.finish()
    return Plan(test, ordinary, builtin, KINDS[kind], default, back, forward)


def emit(rule):
    p = read(rule)
    return f"""namespace Promotion {{
    fn Premises(t: Target) → Sort {{
        match t.method {{
            ECMAScriptCall => (Value::Object(t.id).is_constructor(λ _ => t.construct.is_some()) = {p.prior})
                ∧ t.extensible = true
                ∧ t.existing = None,
            BuiltinCall => Unit,
        }}
    }}

    fn make(
        t: Target,
        requested: Option<Bool>,
        supplied: Option<ℕ>,
        next, object_proto: ℕ,
        valid: Premises(t),
    ) → Change {{
        let method: Closure::Construct := match t.method {{
            ECMAScriptCall => {p.ordinary},
            BuiltinCall => {p.builtin},
        }};
        let writable := match requested {{
            None => {p.default},
            Some(w) => w,
        }};
        let (id, fresh) := match supplied {{
            None => {{
                let initial := CreationHeap::ready(Some(object_proto), []);
                let back := Closure::Property::mk(constructor, DataProperty(Object(t.id), writable, {p.back[0]}, {p.back[1]}));
                (next, Some(Allocation::mk(next, initial, back)))
            }},
            Some(existing) => (existing, None),
        }};
        let forward := Closure::Property::mk(prototype, DataProperty(Object(id), writable, {p.forward[0]}, {p.forward[1]}));
        Change::mk(t.id, method, {p.kind}, fresh, forward)
    }}
}}"""


def compare(rule):
    # Abbreviation under a fresh name. Retain the new precondition
    # when comparing the functions, so changes to assertions matter.
    code = emit(rule).replace("Premises", "CandidatePremises").replace("fn make(", "fn candidate_make(")
    return code + """

namespace Promotion {
    theorem same_premises(t: Target): CandidatePremises(t) = Premises(t) { Refl() }

    theorem same_result(t: Target, w: Option<Bool>, p: Option<ℕ>, next, base: ℕ, h: Premises(t)):
        candidate_make(t, w, p, next, base, h) = make(t, w, p, next, base, h)
    { Refl() }
}"""
