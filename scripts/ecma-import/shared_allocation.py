#!/usr/bin/env python3
"""Check shared allocation as published, then compare unmerged ecma262 #4023.

CreateSharedByteDataBlock is well typed. At AllocateSharedArrayBuffer 9.3
we require the specific published type error, including its argument and
path. Only the proposal is lowered for this caller. Neither reading enters
the main operation count.
"""
from dataclasses import dataclass, replace
import re
import sys

import check_calls
import contracts
import source
from buffer_model import AGENT, EXECUTION_2025, event_record
from call_sites import calls
from references import Reader
from source import DIRECTORY, PARAMETER, clauses, numbered, read_algorithms
from structured import require
from tc39_proposal import LENGTH, pins, read_pin, regenerate

CREATE = "sec-createsharedbytedatablock"
ALLOCATE = "sec-allocatesharedarraybuffer"
HEADERS = {
    CREATE: "CreateSharedByteDataBlock ( _size_: a non-negative integer, ): "
            "either a normal completion containing a Shared Data Block or a throw completion",
    ALLOCATE: "AllocateSharedArrayBuffer ( _constructor_: a constructor, _byteLength_: a non-negative integer, "
              "optional _maxByteLength_: a non-negative integer or ~empty~, ): "
              "either a normal completion containing a SharedArrayBuffer or a throw completion",
}
BLOCK = DIRECTORY / "shared_creation.hthr"
BUFFER = DIRECTORY / "shared_allocation.hthr"


def excerpt(text, revision):
    parts = clauses(text, HEADERS)
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    return "\n\n".join([notice, *(parts[k] for k in HEADERS)]) + "\n"


PINS = pins("allocation",
            "77904cf26aa3f03fa5e31e7ef12a45005ac8a53ba7d4f0a46178d2889c05665a",
            "274f3eb77b230f7ae4abbee7e3c538e0ada7258b6154f8ae1f1dd3e7a38fe353",
            "9de108baa6d735e0cc4c6da667afde3bc2f5d25029325a9042b0299d43d04254")


def snapshot(path, raw=None):
    return read_pin(PINS, path, raw, excerpt)


@dataclass(frozen=True)
class Write:
    order: str
    no_tear: str
    width: int


@dataclass(frozen=True)
class Block:
    byte: int
    event: Write


@dataclass(frozen=True)
class Allocation:
    common: str
    growable: tuple
    fixed: str
    length_size: int
    event: Write | None


SLOTS = {"ArrayBufferData": "BufferDataName", "ArrayBufferByteLength": "BufferLengthName",
         "ArrayBufferByteLengthData": "BufferLengthDataName", "ArrayBufferMaxByteLength": "BufferMaxLengthName"}
ORDERS = {"~init~": "OrderInit", "~seq-cst~": "SeqCst", "~unordered~": "OrderUnordered"}
SLOT = r"\[\[(\w+)\]\]"
NAME = "(" + PARAMETER.pattern + ")"


class AllocationReader(Reader):
    def __init__(self, rule):
        super().__init__(rule)
        self.types = {}
        self.length_block = None

    def local(self, name, ty):
        require(name not in self.bound, f"step {self.index} rebinds {name}")
        self.bound.add(name)
        self.types[name] = ty
        return name

    def typed(self, expr, ty, depth=0):
        name = self.bind(expr, depth)
        self.types[name] = ty
        return name

    def events(self, execution, depth=0):
        return self.typed(f"the Agent Events Record of {execution}.[[EventsRecords]] "
                          "whose [[AgentSignifier]] is AgentSignifier()", "EventsRecord", depth)

    def write(self, block, index, payload, events):
        fields = {"Order": "@ORDER@", "NoTear": "@FLAG@", "Block": block, "ByteIndex": index,
                  "ElementSize": "@SIZE@", "Payload": payload}
        expected = event_record("WriteSharedMemory", fields)
        pattern = re.escape(f"Append {expected} to {events}.[[EventList]].")
        order, flag, width = self.match(pattern.replace("@ORDER@", "(~[-a-z]+~)")
                                        .replace("@FLAG@", r"\*(true|false)\*").replace("@SIZE@", "([1-9][0-9]*)"), 1)
        require(order in ORDERS, f"unknown memory order {order}")
        return Write(ORDERS[order], flag, int(width))

    def create(self, earlier):
        size = self.names["_size_"]
        name, = self.match(f"Let {NAME} be " + re.escape(
            f"a new Shared Data Block value consisting of {size} bytes. If it is impossible to create "
            "such a Shared Data Block, throw a *RangeError* exception."))
        block = self.local(name, "SharedBlock")
        if earlier:
            execution = self.bind(EXECUTION_2025)
        else:
            agent = self.typed(AGENT, "AgentRecord")
            execution = self.bind(f"{agent}.[[CandidateExecution]]")
        events = self.events(execution)
        zero, byte = self.match(rf"Let {NAME} be « (0|[1-9][0-9]*) »\.")
        self.local(zero, "List<u8>")
        require(int(byte) < 256, "expected a byte")
        i, = self.match(f"For each index {NAME} of {block}, do")
        self.local(i, "Index")
        event = self.write(block, i, zero, events)
        require(event.width == 1, "one byte of initialization payload")
        self.expect(f"Return {block}.")
        return Block(int(byte), event)

    def choose(self, test, yes, no, ty, earlier):
        otherwise = "otherwise" if earlier else "else"
        a, b = self.match(re.escape(f"If {test}, let ") + NAME + re.escape(f" be {yes}; {otherwise} let ")
                          + NAME + re.escape(f" be {no}."))
        require(a == b, "both branches must bind the same name")
        return self.local(a, ty)

    def allocate(self, earlier, proposal):
        ctor, n, m = (self.names[f"_{k}_"] for k in ("constructor", "byteLength", "maxByteLength"))
        slots, data = self.match(rf"Let {NAME} be « {SLOT} »\.")
        self.local(slots, "List<SlotName>")
        flag = self.choose(f"{m} is present and {m} is not ~empty~", "*true*", "*false*", "Boolean", earlier)
        self.expect(f"If {flag} is *true*, then")
        self.expect(f"If {n} > {m}, throw a *RangeError* exception.", 1)
        grow = self.match(rf"Append {SLOT} and {SLOT} to {slots}\.", 1)
        self.expect("Else,")
        fixed, = self.match(rf"Append {SLOT} to {slots}\.", 1)
        require(data == "ArrayBufferData" and fixed == "ArrayBufferByteLength"
                and set(grow) == {"ArrayBufferByteLengthData", "ArrayBufferMaxByteLength"}, "unexpected buffer slots")
        obj = self.typed(f'? OrdinaryCreateFromConstructor({ctor}, *"%SharedArrayBuffer.prototype%"*, {slots})',
                         "Object")
        size = self.choose(f"{flag} is *true*", m, n, "Index", earlier)
        block = self.typed(f"? CreateSharedByteDataBlock({size})", "SharedBlock")
        self.expect(f"Set {obj}.[[{data}]] to {block}.")
        self.expect(f"If {flag} is *true*, then")
        self.expect(f"Assert: {n} ≤ {m}.", 1)
        length_block, width = self.match(rf"Let {NAME} be \? CreateSharedByteDataBlock\(([1-9][0-9]*)\)\.", 1)
        self.length_block = self.local(length_block, "SharedBlock")
        require(int(width) == 8, "the length block must contain a BigUint64")
        event = None
        if proposal:
            agent = self.typed(AGENT, "AgentRecord", 1)
            payload = self.typed(f"NumericToRawBytes(~biguint64~, ℤ({n}), {agent}.[[LittleEndian]])", "List<u8>", 1)
            execution = self.bind(f"{agent}.[[CandidateExecution]]", 1)
            events = self.events(execution, 1)
            event = self.write(length_block, "0", payload, events)
            require(event.width == int(width), "the write and length block must have equal sizes")
        else:
            self.expect(f"Perform SetValueInBuffer({length_block}, 0, ~biguint64~, ℤ({n}), *true*, ~seq-cst~).", 1)
        self.expect(f"Set {obj}.[[ArrayBufferByteLengthData]] to {length_block}.", 1)
        self.expect(f"Set {obj}.[[ArrayBufferMaxByteLength]] to {m}.", 1)
        self.expect("Else,")
        self.expect(f"Set {obj}.[[{fixed}]] to {n}.", 1)
        self.expect(f"Return {obj}.")
        return Allocation(SLOTS[data], tuple(SLOTS[k] for k in grow), SLOTS[fixed], int(width), event)


@dataclass(frozen=True)
class Diagnostic:
    operation: str
    path: tuple
    call: str
    position: int
    found: str
    expected: str

    def __str__(self):
        step = ".".join(map(str, self.path))
        return (f"{self.operation} {step}, {self.call} argument {self.position} "
                f"has type {self.found}, expected {self.expected}")


PUBLISHED = Diagnostic("AllocateSharedArrayBuffer", (9, 3), "SetValueInBuffer", 1, "SharedBlock", "ArrayBuffer")


def audit(rule, reader, catalog):
    """Check every actual argument, including those after the published error."""
    variables = check_calls.initial(rule, catalog) | reader.types
    diagnostics = []
    for path, raw in numbered(rule):
        for site in calls(raw):
            try:
                result = check_calls.check_site(rule, site, variables, catalog)
            except check_calls.ArgumentMismatch as exc:
                if (site.name != PUBLISHED.call or not site.args or site.args[0] != reader.length_block
                        or exc.value != reader.length_block):
                    raise
                decl = catalog[site.name]
                diagnostics.append(Diagnostic(rule.name, path, site.name, 1, exc.inferred, exc.expected))
                args = [check_calls.argument(value, ty, variables, catalog)
                        for value, ty in zip(site.args[1:], decl.inputs[1:])]
            else:
                args = result["arguments"]
            require(not any(a["refine"] for a in args), f"{rule.name} {path}: unproved type in {site.name}")
    return tuple(diagnostics)


def interfaces():
    return contracts.catalog(contracts.pinned(), read_algorithms(source.pinned_snapshot()))


def read(text, *, proposal=False, catalog=None):
    rules = read_algorithms(text, headers=HEADERS, productions={})
    block, caller = map(AllocationReader, rules)
    earlier = len(block.lines) == 7
    left = block.create(earlier)
    right = caller.allocate(earlier, proposal)
    base = interfaces() if catalog is None else catalog
    types = base | {r.name: contracts.contract(r.name, "operation", r.clause, r.header) for r in rules}
    errors = ()
    for rule, reader in zip(rules, (block, caller), strict=True):
        require(reader.index == len(rule.steps), f"unexpected trailing step in {rule.name}")
        errors += audit(rule, reader, types)
    require(errors == (() if proposal else (PUBLISHED,)), f"unexpected allocation diagnostics {errors!r}")
    return left, right


def emit_block(block):
    e = block.event
    return f"""// ECMA-262 {source.REVISION}. © 2026 Ecma International. See LICENSE-ECMA.
// Regenerate with scripts/ecma-import/shared_allocation.py --write.
import self::allocation_data;

namespace SharedAllocation {{
    // ECMA-262 #sec-createsharedbytedatablock
    fn init_event(block: SharedBlock, who, start: ℕ, order: Walk(block.capacity), j: ℕ) → MemoryEvent {{
        WriteSharedMemory(SharedAccess::mk(who, start + j, {e.order}, {e.no_tear}, block, order.index(j), {e.width}), [{block.byte}])
    }}

    fn initialize(
        block: SharedBlock,
        agent: BufferAgent,
        ex: CandidateExecution,
        order: Walk(block.capacity),
    ) → CandidateExecution {{
        let who := agent.signifier();
        let start := ex.events(who).len();
        let events := block.capacity.range().map(init_event(block, who, start, order));
        append(ex, who, events)
    }}

    fn allocate<X>(p: Policy<X>, s: Heap<X>, size: ℕ) → SharedBlock × Heap<X> {{
        let block := SharedBlock::mk(s.ambient.next_block, size);
        let out := initialize(block, p.agent, s.ambient.execution, p.walk(block));
        (block, reserve(s, out))
    }}

    fn create<X>(p: Policy<X>, ops: PropertyOps<Heap<X>>, size: ℕ) → Eval<Heap<X>, SharedBlock> {{
        Eval::mk(λ s => if p.possible(s, size) {{
            let result := allocate(p, s, size);
            (Ok(result.fst), result.snd)
        }} else {{
            ops.error(RangeError).run(s)
        }})
    }}
}}
"""


def emit_allocation(plan):
    require(plan.event, "cannot lower SetValueInBuffer on a bare Shared Data Block")
    e = plan.event
    grow = ", ".join([plan.common, *plan.growable])
    return f"""// ECMA-262 {source.REVISION}. © 2026 Ecma International. See LICENSE-ECMA.
// Regenerate with scripts/ecma-import/shared_allocation.py --write.
// AllocateSharedArrayBuffer with the unmerged ecma262#4023 hunk at
// {LENGTH.head}. The original call fails its input contract.
import self::shared_creation;

namespace SharedAllocation {{
    // NumericToRawBytes specialized to a non-negative BigInt. The
    // specialization is proved against the generated operation.
    fn payload(agent: BufferAgent, length: ℕ) → List<u8> {{
        RawBytes::order(agent.little, RawBytes::encode({e.width}, BigN::unsigned({e.width * 8}, OfNat(length))))
    }}

    fn mark(agent: BufferAgent, block: SharedBlock, length: ℕ, ex: CandidateExecution) → CandidateExecution {{
        let bytes := payload(agent, length);
        let who := agent.signifier();
        let event := SharedAccess::mk(who, ex.events(who).len(), {e.order}, {e.no_tear}, block, 0, {e.width});
        ex.append(who, WriteSharedMemory(event, bytes))
    }}

    fn finish<X>(s: Heap<X>, id: ℕ, len: SharedBlock, n, max: ℕ, agent: BufferAgent) → Heap<X> {{
        let out := mark(agent, len, n, s.ambient.execution);
        let t := s with {{ ambient = s.ambient with {{ execution = out }} }};
        t.initialize_slot(id, BufferLengthDataName, SharedData(len)).initialize_slot(id, BufferMaxLengthName, ByteCount(max))
    }}

    fn layout(max: Option<ℕ>) → List<SlotName> {{
        match max {{
            Some(_) => [{grow}],
            None => [{plan.common}, {plan.fixed}],
        }}
    }}

    fn install<X>(
        p: Policy<X>,
        ops: PropertyOps<Heap<X>>,
        id, n: ℕ,
        max: Option<ℕ>,
        block: SharedBlock,
    ) → Eval<Heap<X>, ℕ> {{
        let _ <- Eval::modify(λ s => s.initialize_slot(id, {plan.common}, SharedData(block)));
        match max {{
            Some(m) => {{
                let length <- create(p, ops, {plan.length_size});
                Eval::mk(λ s => (Ok(id), finish(s, id, length, n, m, p.agent)))
            }},
            None => Eval::mk(λ s => (Ok(id), s.initialize_slot(id, {plan.fixed}, ByteCount(n)))),
        }}
    }}

    fn attach<X>(p: Policy<X>, ops: PropertyOps<Heap<X>>, id, n: ℕ, max: Option<ℕ>) → Eval<Heap<X>, ℕ> {{
        let size := match max {{
            Some(m) => m,
            None => n,
        }};
        let block <- create(p, ops, size);
        install(p, ops, id, n, max, block)
    }}

    fn with_limit<X>(
        p: Policy<X>,
        ops: PropertyOps<Heap<X>>,
        realms: Realms<Heap<X>>,
        ctor, n: ℕ,
        max: Option<ℕ>,
    ) → Eval<Heap<X>, ℕ> {{
        let invalid := match max {{
            Some(m) => ! Nat::le_bool(n, m),
            None => false,
        }};
        if invalid {{
            ops.error(RangeError)
        }} else {{
            let id <- realms.ordinary_create_from_constructor(ops, ctor, shared_proto, Some(layout(max)));
            attach(p, ops, id, n, max)
        }}
    }}

    fn proposed<X>(
        p: Policy<X>,
        ops: PropertyOps<Heap<X>>,
        realms: Realms<Heap<X>>,
        ctor, n: ℕ,
        request: Option<Option<ℕ>>,
    ) → Eval<Heap<X>, ℕ> {{
        let max := match request {{
            Some(Some(m)) => Some(m),
            _ => None,
        }};
        with_limit(p, ops, realms, ctor, n, max)
    }}
}}
"""


def checked(texts, catalog=None):
    catalog = interfaces() if catalog is None else catalog
    published = [read(t, catalog=catalog) for t in texts]
    proposed = [read(LENGTH.compare(t), proposal=True, catalog=catalog) for t in texts]
    require(len(set(published)) == len(set(proposed)) == 1, "shared allocation disagrees across editions")
    block, plan = proposed[0]
    require(published[0] == (block, replace(plan, event=None)), "expected only the #4023 replacement")
    return {BLOCK: emit_block(block), BUFFER: emit_allocation(plan)}


def review(text, *, full=False, catalog=None):
    if not full and all(f'id="{k}"' not in text for k in HEADERS):
        return False
    catalog = interfaces() if catalog is None else catalog
    forms = [snapshot(path) for path in PINS]
    require(read(text, catalog=catalog) == read(forms[1], catalog=catalog), "shared allocation changed")
    for path, result in checked(forms, catalog).items():
        require(path.read_bytes() == result.encode(), f"stale {path.name}")
    return True


def main():
    regenerate(__doc__, PINS, snapshot, checked)
    print(f"Published at all three pins: {PUBLISHED}.")
    print("CreateSharedByteDataBlock and the unmerged #4023 alternative pass the call checks.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
