"""Read addition, method selection and the rejection shorthand from the draft."""
from dataclasses import dataclass
import re
from textwrap import dedent

import draft
from references import Reader
from source import Algorithm, DIRECTORY, PARAMETER, clauses, read_algorithms
from structured import require


ADD = "sec-adddisposableresource"
GET = "sec-getdisposemethod"
REJECT = "sec-ifabruptrejectpromise"
HEADERS = {
    ADD: ("AddDisposableResource ( _stack_: a List of DisposableResource Records, _value_: an ECMAScript "
          "language value, _kind_: ~sync-dispose~ or ~async-dispose~, optional _method_: a function object, "
          "): either a normal completion containing ~unused~ or a throw completion"),
    GET: ("GetDisposeMethod ( _value_: an ECMAScript language value, _kind_: ~sync-dispose~ or ~async-dispose~, "
          "): either a normal completion containing either a function object or *undefined*, or a throw completion"),
}
IDS = (*HEADERS, REJECT)
OUTPUT = DIRECTORY / "registration.hthr"
SYMBOLS = {"dispose": "dispose", "asyncDispose": "async_dispose"}


def shorthand(text):
    # There are two emu-algs. The first is the notation, the second
    # is its expansion. Bind the operands before reading the expansion.
    section = clauses(text, (REJECT,))[REJECT]
    code = dedent(section).splitlines()
    name = "IfAbruptRejectPromise"
    token = "(" + PARAMETER.pattern + ")"
    match = re.fullmatch(r"  <h1>IfAbruptRejectPromise \( " + token + ", " + token + r" \)</h1>", code[1])
    require(match and match[1] != match[2], "expected distinct promise shorthand operands")
    value, cap = match.groups()
    require(code[:8] == [
        f'<emu-clause id="{REJECT}" aoid="{name}">',
        code[1],
        "  <p>IfAbruptRejectPromise is a shorthand for a sequence of algorithm steps that use a PromiseCapability "
        "Record. An algorithm step of the form:</p>",
        "  <emu-alg>",
        f"    1. {name}({value}, {cap}).",
        "  </emu-alg>",
        "  <p>means the same thing as:</p>",
        "  <emu-alg>",
    ] and code[-2:] == ["  </emu-alg>", "</emu-clause>"], "expected promise shorthand and expansion")
    require(all(line.startswith("    ") for line in code[8:-2]), "bad promise shorthand indentation")
    steps = tuple(line[4:] for line in code[8:-2])
    start = text.count("\n", 0, text.index(section)) + 9
    return Algorithm(REJECT, "", steps, start, code[1].strip()[4:-5], ((value, "_value_"), (cap, "_cap_")))


def rules(text):
    return (*read_algorithms(text, headers=HEADERS, productions={}), shorthand(text))


@dataclass(frozen=True)
class Selection:
    sync: str
    first: str
    fallback: str
    arity: int


class RegistrationReader(Reader):
    def reject(self):
        v, cap = self.names["_value_"], self.names["_cap_"]
        self.expect(f"Assert: {v} is a Completion Record.")
        self.expect(f"If {v} is an abrupt completion, then")
        self.expect(f"Perform ? Call({cap}.[[Reject]], *undefined*, « {v}.[[Value]] »).", 1)
        self.expect(f"Return {cap}.[[Promise]].", 1)
        self.expect(f"Set {v} to ! {v}.")
        self.finish()

    def add(self):
        stack, val, kind, method = (self.names[k] for k in ("_stack_", "_value_", "_kind_", "_method_"))

        def record(v, k, m):
            return ("the DisposableResource Record { [[ResourceValue]]: " + v + ", [[Kind]]: " + k
                    + ", [[DisposeMethod]]: " + m + " }")

        self.expect(f"If {method} is present, then")
        self.expect(f"Assert: {val} is *undefined*.", 1)
        item = self.bind(record("*undefined*", kind, method), 1)
        self.expect(f"Else if {val} is either *undefined* or *null*, then")
        self.expect(f"If {kind} is ~sync-dispose~, return ~unused~.", 1)
        self.expect(f"NOTE: When {val} is either *undefined* or *null* and {kind} is ~async-dispose~, we record "
                    "that the resource was evaluated to ensure we will still perform an Await when resources are "
                    "later disposed.", 1)
        empty = record("*undefined*", "~async-dispose~", "*undefined*")
        self.expect(f"Let {item} be {empty}.", 1)
        self.expect("Else,")
        self.expect(f"Set {method} to ? GetDisposeMethod({val}, {kind}).", 1)
        self.expect(f"If {method} is *undefined*, throw a *TypeError* exception.", 1)
        self.expect(f"Let {item} be {record(val, kind, method)}.", 1)
        self.expect(f"Append {item} to {stack}.")
        self.expect("Return ~unused~.")
        self.finish()

    def lookup(self, prefix):
        key = r"%Symbol\.(dispose|asyncDispose)%\)\."
        return re.escape(f"{prefix}? GetMethod({self.names['_value_']}, ") + key

    def bind_method(self):
        name, symbol = self.match(r"Let (" + PARAMETER.pattern + ")" + self.lookup(" be "))
        require(name not in self.bound, f"duplicate method {name}")
        self.bound.add(name)
        return name, SYMBOLS[symbol]

    def get(self):
        val, kind = self.names["_value_"], self.names["_kind_"]
        self.expect(f"If {val} is not an Object, throw a *TypeError* exception.")
        sync, = self.match(self.lookup(f"If {kind} is ~sync-dispose~, return "))
        self.expect(f"Assert: {kind} is ~async-dispose~.")
        preferred, first = self.bind_method()
        self.expect(f"If {preferred} is not *undefined*, return {preferred}.")
        captured, fallback = self.bind_method()
        self.expect(f"If {captured} is *undefined*, return *undefined*.")
        closure = self.bind_between("Let ", " be a new Abstract Closure with no parameters that captures "
                                    f"{captured} and performs the following steps when called:")
        obj = self.bind("the *this* value", 1)
        cap = self.bind("! NewPromiseCapability(%Promise%)", 1)
        result = self.bind(f"Completion(Call({captured}, {obj}))", 1)
        self.expect(f"IfAbruptRejectPromise({result}, {cap}).", 1)
        self.expect(f"Perform ! Call({cap}.[[Resolve]], *undefined*, « *undefined* »).", 1)
        self.expect(f"Return {cap}.[[Promise]].", 1)
        self.expect("NOTE: This function is not observable to user code. It is used to ensure that a Promise returned "
                    "from a synchronous `%Symbol.dispose%` method will not be awaited and that a synchronous "
                    "exception will be translated to a rejected Promise.")
        prefix = f"Return CreateBuiltinFunction({closure}, "
        arity, = self.match(re.escape(prefix) + r'([0-9]+), \*""\*, « »\)\.')
        self.finish()
        return Selection(SYMBOLS[sync], first, fallback, int(arity))


def plan(text):
    return selection(*rules(text))


def selection(add, get, reject):
    RegistrationReader(add).add()
    RegistrationReader(reject).reject()
    return RegistrationReader(get).get()


def render(selection):
    return f"""// Translated from tc39/ecma262@{draft.REVISION}, spec.html.
// © Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/disposal.py --write.
import self::registration_inputs;

namespace Registration {{
    // IfAbruptRejectPromise
    fn if_abrupt<S>(
        vm: Calls<S>,
        cap: Capability<S>(vm),
        r: Result<Value, Value>,
        next: Value → Eval<S, Value>,
    ) → Eval<S, Value> {{
        match r {{
            Err(e) => {{
                let _ <- vm.call(Object(cap.reject), Undefined, Some([e]));
                Eval::pure(Object(cap.promise))
            }},
            Ok(x) => next(x),
        }}
    }}

    // GetDisposeMethod step 8. The wrapper does not adopt the result.
    fn wrap<S>(vm: Calls<S>, make: New(vm), f: Builtin::Product<ℕ>, obj: Value) → Eval<S, Value> {{
        Eval::mk(λ s => {{
            let (cap, t) := make(f.realm, s);
            let (r, u) := vm.call(Object(f.code), obj, None).run(t);
            if_abrupt(vm, cap, r, λ _ => {{
                let _ <- perform(vm.call(Object(cap.resolve), Undefined, Some([Undefined])), cap.resolves);
                Eval::pure(Object(cap.promise))
            }}).run(u)
        }})
    }}

    // GetDisposeMethod step 10. Reduce the private construction
    // to its product, with CreateBuiltinFunction checked at every use.
    fn adapter(rt: Builtin::Runtime, id: ℕ) → Builtin::Product<ℕ> {{ Arg::anonymous(rt, id, {selection.arity}) }}

    theorem creates(rt: Builtin::Runtime, id: ℕ):
        Builtin::create(rt, Builtin::Request::mk(Builtin::Behaviour::mk(id, false), Arity({selection.arity}),
            PublicName(StringKey(JSString::units([]))), [], Builtin::defaults)) = Some(adapter(rt, id))
    {{
        Refl()
    }}

    fn direct(m: Option<ℕ>) → Option<Method> {{
        match m {{
            Some(id) => Some(DirectDispose(id)),
            None => None,
        }}
    }}

    fn adapted(rt: Builtin::Runtime, m: Option<ℕ>) → Option<Method> {{
        match m {{
            Some(id) => Some(AdaptDispose(adapter(rt, id))),
            None => None,
        }}
    }}

    // GetDisposeMethod
    fn get<S>(g: Context<S>, v: Value, kind: Disposal::Kind) → Eval<S, Option<Method>> {{
        match v {{
            Object(_) => match kind {{
                SyncDispose => g.vm.get_method(v, SymbolKey(g.keys.{selection.sync})).map(direct),
                AsyncDispose => {{
                    let m <- g.vm.get_method(v, SymbolKey(g.keys.{selection.first}));
                    match m {{
                        Some(id) => Eval::pure(Some(DirectDispose(id))),
                        None => g.vm.get_method(v, SymbolKey(g.keys.{selection.fallback})).map(adapted(g.rt)),
                    }}
                }},
            }},
            _ => g.vm.ops.error(TypeError),
        }}
    }}

    // AddDisposableResource steps 1 to 3
    fn prepare<S>(
        g: Context<S>,
        kind: Disposal::Kind,
        input: Input(g.vm.has_call),
    ) → Eval<S, Option<Disposal::Resource<Method>>> {{
        match input {{
            Supplied(id, _) => Eval::pure(Some(Registered(kind, None, DirectDispose(id)))),
            Initializer(v) => if v == Undefined || v == Null {{
                match kind {{
                    SyncDispose => Eval::pure(None),
                    AsyncDispose => Eval::pure(Some(EmptyAsync)),
                }}
            }} else {{
                let method <- get(g, v, kind);
                match method {{
                    None => g.vm.ops.error(TypeError),
                    Some(m) => Eval::pure(Some(Registered(kind, object_id(v), m))),
                }}
            }},
        }}
    }}

    // AddDisposableResource steps 4 and 5
    fn add<S>(g: Context<S>, kind: Disposal::Kind, input: Input(g.vm.has_call)) → Eval<Active<S>, Unit> {{
        Eval::mk(λ s => {{
            let (r, u) := prepare(g, kind, input).run(s.state);
            match r {{
                Err(e) => (Err(e), Active::mk(s.stack, u)),
                Ok(None) => (Ok(()), Active::mk(s.stack, u)),
                Ok(Some(x)) => (Ok(()), Active::mk(s.stack ++ [x], u)),
            }}
        }})
    }}
}}
"""
