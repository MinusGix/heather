"""Read the buffer rules with explicit local bindings and record fields.

A shared block is never interchangeable with a JS buffer object.
Every shared read carries the actual event and its chosen bytes.
"""
import re

import buffer_emit
from raw_model import size
from references import Reader
from source import (BUFFER_GET, BUFFER_LENGTH, BUFFER_SET, DETACHED, FIXED_BUFFER,
                    GROWABLE, PARAMETER, SHARED_BUFFER, SHARED_READ, SIGNIFIER)
from structured import require

EXECUTION_2025 = "the [[CandidateExecution]] field of the surrounding agent's Agent Record"
ENDIAN_2025 = "the value of the [[LittleEndian]] field of the surrounding agent's Agent Record"
AGENT = "the Agent Record of the surrounding agent"
CHOICE = ("In implementations, {raw} is the result of a non-atomic or atomic read instruction on the "
          "underlying hardware. The nondeterminism is a semantic prescription of the memory model "
          "to describe observable behaviour of hardware with weak consistency.")


BOOL = r"\*(true|false)\*"


def select(test, yes, no):
    """Only collapse the two non-constant trees when their arms justify it."""
    if yes == no:
        return yes
    if yes == "true":
        return test
    return f"! ({test})" if " && " in test else "! " + test


def event_record(name, fields):
    return name + " { " + ", ".join(f"[[{k}]]: {v}" for k, v in fields.items()) + " }"


class BufferReader(Reader):
    def __init__(self, rule, earlier=False):
        super().__init__(rule)
        self.earlier = earlier
        self.alternative = "otherwise" if earlier else "else"
        self.types = {}
        self.predicate_body = None
        self.tear = None
        self.clause = rule.clause

    def param(self, name):
        return self.names[f"_{name}_"]

    def typed(self, expr, ty, depth=0):
        name = self.bind(expr, depth)
        self.types[name] = ty
        return name

    def predicate(self):
        arg = self.param("arrayBuffer" if self.clause in (DETACHED, FIXED_BUFFER) else "obj")
        if self.earlier and self.clause == SHARED_BUFFER:
            data = self.bind(f"{arg}.[[ArrayBufferData]]")
            self.expect(f"If {data} is *null*, return *false*.")
            self.expect(f"If {data} is a Data Block, return *false*.")
            self.expect(f"Assert: {data} is a Shared Data Block.")
            self.expect("Return *true*.")
            self.predicate_body = """
    match b {
        DetachedBuffer(_) => false,
        LocalBuffer(_, _) => false,
        SharedBuffer(_, _) => true,
    }
"""
            return
        condition = {
            DETACHED: f"{arg}.[[ArrayBufferData]] is *null*",
            FIXED_BUFFER: f"{arg} has an [[ArrayBufferMaxByteLength]] internal slot",
            SHARED_BUFFER: f"{arg}.[[ArrayBufferData]] is a Shared Data Block",
            GROWABLE: (f"IsSharedArrayBuffer({arg}) is *true* and "
                       f"{arg} has an [[ArrayBufferByteLengthData]] internal slot"),
        }[self.clause]
        yes, = self.match(re.escape(f"If {condition}, return ") + BOOL + r"\.")
        no, = self.match("Return " + BOOL + r"\.")
        if self.clause in (DETACHED, SHARED_BUFFER):
            pattern = "DetachedBuffer(_)" if self.clause == DETACHED else "SharedBuffer(_, _)"
            self.predicate_body = f"""
    match b {{
        {pattern} => {yes},
        _ => {no},
    }}
"""
        else:
            test = "b.has_maximum()" if self.clause == FIXED_BUFFER else "b.is_shared() && b.has_length_block()"
            self.predicate_body = " " + select(test, yes, no) + " "

    def agent_events(self, agent, block, width, depth=0, payload=None):
        execution = self.bind(EXECUTION_2025 if self.earlier else f"{agent}.[[CandidateExecution]]", depth)
        events = self.bind(f"the Agent Events Record of {execution}.[[EventsRecords]] "
                           "whose [[AgentSignifier]] is AgentSignifier()", depth)
        typed, lane = self.param("isTypedArray"), self.param("type")
        order, at = self.param("order"), self.param("byteIndex")
        test = f"If {typed} is *true* and IsNoTearConfiguration({lane}, {order}) is *true*, let "
        flag, yes, no = self.match(
            re.escape(test) + f"({PARAMETER.pattern}) be {BOOL}; {self.alternative} " + r"let \1 be " + BOOL + r"\.", depth)
        self.tear = (yes, no)
        require(flag not in self.bound, f"duplicate tear flag {flag}")
        self.bound.add(flag)
        fields = {"Order": order, "NoTear": flag, "Block": block, "ByteIndex": at, "ElementSize": width}
        if payload is not None:
            event = event_record("WriteSharedMemory", fields | {"Payload": payload})
            self.expect(f"Append {event} to {events}.[[EventList]].", depth)
            return
        raw = self.bind(f"a List of length {width} whose elements are nondeterministically chosen byte values")
        self.expect("NOTE: " + CHOICE.format(raw=raw))
        event = self.bind(event_record("ReadSharedMemory", fields))
        self.expect(f"Append {event} to {events}.[[EventList]].")
        choice = event_record("Chosen Value Record", {"Event": event, "ChosenValue": raw})
        self.expect(f"Append {choice} to {execution}.[[ChosenValues]].")
        self.expect(f"Return {raw}.")

    def byte_length(self):
        obj, order = self.param("arrayBuffer"), self.param("order")
        if self.earlier:
            self.expect(f"If IsSharedArrayBuffer({obj}) is *true* and "
                        f"{obj} has an [[ArrayBufferByteLengthData]] internal slot, then")
        else:
            self.expect(f"If IsGrowableSharedArrayBuffer({obj}) is *true*, then")
        block = self.typed(f"{obj}.[[ArrayBufferByteLengthData]]", "SharedBlock", 1)
        raw = self.typed(f"GetRawBytesFromSharedBlock({block}, 0, ~biguint64~, *true*, {order})", "List<u8>", 1)
        source = ENDIAN_2025 if self.earlier else f"{self.bind(AGENT, 1)}.[[LittleEndian]]"
        little = self.typed(source, "Boolean", 1)
        self.expect(f"Return ℝ(RawBytesToNumeric(~biguint64~, {raw}, {little})).", 1)
        self.expect(f"Assert: IsDetachedBuffer({obj}) is *false*.")
        self.expect(f"Return {obj}.[[ArrayBufferByteLength]].")

    def access(self):
        obj, at, lane = self.param("arrayBuffer"), self.param("byteIndex"), self.param("type")
        typed, order = self.param("isTypedArray"), self.param("order")
        little = self.param("isLittleEndian")
        write = self.clause == BUFFER_SET
        self.expect(f"Assert: IsDetachedBuffer({obj}) is *false*.")
        self.expect(f"Assert: There are sufficient bytes in {obj} starting at {at} to represent a value of {lane}.")
        if write:
            v = self.param("value")
            self.expect(f"Assert: {v} is a BigInt if IsBigIntElementType({lane}) is *true*; {self.alternative}, {v} is a Number.")
        block = self.bind(f"{obj}.[[ArrayBufferData]]")
        width = self.bind(size(lane))
        shared = f"If IsSharedArrayBuffer({obj}) is *true*, then"
        if write:
            agent = None if self.earlier else self.bind(AGENT)
        else:
            self.expect(shared)
            self.expect(f"Assert: {block} is a Shared Data Block.", 1)
            # This local is passed to an abstract call only on this branch.
            self.types[block] = "SharedBlock"
            raw = self.typed(f"GetRawBytesFromSharedBlock({block}, {at}, {lane}, {typed}, {order})", "List<u8>", 1)
            self.expect("Else,")
            self.expect(f"Let {raw} be a List whose elements are bytes from {block} at indices "
                        f"in the interval from {at} (inclusive) to {at} + {width} (exclusive).", 1)
            self.expect(f"Assert: The number of elements in {raw} is {width}.")
        if self.earlier:
            self.expect(f"If {little} is not present, set {little} to {ENDIAN_2025}.")
        else:
            self.expect(f"If {little} is not present, then")
            if not write:
                agent = self.bind(AGENT, 1)
            self.expect(f"Set {little} to {agent}.[[LittleEndian]].", 1)
        if not write:
            self.expect(f"Return RawBytesToNumeric({lane}, {raw}, {little}).")
            return
        payload = self.bind(f"NumericToRawBytes({lane}, {v}, {little})")
        self.expect(shared)
        self.agent_events(agent, block, width, 1, payload)
        self.expect("Else,")
        self.expect(f"Store the individual bytes of {payload} into {block}, starting at {block}[{at}].", 1)
        self.expect("Return ~unused~.")


def read(rule, earlier=False):
    r = BufferReader(rule, earlier)
    if rule.clause == SIGNIFIER:
        agent = r.bind(AGENT)
        r.expect(f"Return {agent}.[[Signifier]].")
    elif rule.clause in (DETACHED, FIXED_BUFFER, SHARED_BUFFER, GROWABLE):
        r.predicate()
    elif rule.clause == SHARED_READ:
        width = r.bind(size(r.param("type")))
        r.agent_events(None if earlier else r.bind(AGENT), r.param("block"), width)
    elif rule.clause == BUFFER_LENGTH:
        r.byte_length()
    elif rule.clause in (BUFFER_GET, BUFFER_SET):
        r.access()
    else:
        raise ValueError(f"unknown buffer algorithm {rule.label}")
    r.finish()
    return r


# The input language is a set of complete, checked control-flow
# patterns. Only a successful read can instantiate one of them.
def event(reader, order, indent):
    test = select(f"typed && t.no_tear({order})", *reader.tear)
    return (f"let who := agent.signifier();\n{indent}"
            f"let no_tear := {test};\n{indent}"
            f"let event := SharedAccess::mk(who, ex.events(who).len(), {order}, no_tear, block, index, size);")


def body(rule, earlier=False):
    reader = read(rule, earlier)
    if reader.predicate_body is not None:
        return reader.predicate_body
    if rule.clause == SIGNIFIER:
        return " agent.id "
    if rule.clause == SHARED_READ:
        return """
    let size := t.row().size;
    """ + event(reader, "order.tag()", "    ") + """
    let bytes := pick(event).bytes;
    let logged := ex.append(who, ReadSharedMemory(event));
    (bytes, logged.record(event, bytes))
"""
    if rule.clause == BUFFER_LENGTH:
        test = "b.is_shared() && b.has_length_block()" if earlier else "b.is_growable()"
        return """
    if """ + test + """ {
        let block <- b.length_block();
        let result := block.get_raw_bytes(0, EBigUint64, true, order, agent, ex, pick);
        let n <- EBigUint64.from_raw_bytes(result.fst, agent.little).byte_length();
        Some((n, result.snd))
    } else if b.is_detached() {
        None
    } else {
        Some((b.capacity(), ex))
    }
"""
    if rule.clause == BUFFER_GET:
        return """
    let size := t.row().size;
    if b.is_detached() || ! (index + size <= b.capacity()) {
        None
    } else {
        let result <- if b.is_shared() {
            let block <- b.shared();
            Some(block.get_raw_bytes(index, t, typed, order, agent, ex, pick))
        } else {
            let data <- b.local();
            Some((data.fst.window(index, index + size), ex))
        };
        if result.fst.len() == size {
            Some((t.from_raw_bytes(result.fst, agent.byte_order(endian)), result.snd))
        } else {
            None
        }
    }
"""
    if rule.clause == BUFFER_SET:
        return """
    let size := t.row().size;
    if b.is_detached() || ! (index + size <= b.capacity()) || ! v.has_kind(t.is_bigint()) {
        None
    } else {
        let bytes <- t.to_raw_bytes(v, agent.byte_order(endian), nan);
        if b.is_shared() {
            let block <- b.shared();
            """ + event(reader, "order", "            ") + """
            Some((b, ex.append(who, WriteSharedMemory(event, bytes))))
        } else {
            let data <- b.local();
            Some((LocalBuffer(data.fst.put_window(index, bytes), data.snd), ex))
        }
    }
"""
    raise ValueError(f"unknown buffer body {rule.label}")


def operation(rule):
    return buffer_emit.definition(rule.clause, body(rule))


def comparison(rule, *, earlier=False):
    return buffer_emit.compare(rule, body(rule, earlier))
