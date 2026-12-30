#!/usr/bin/env python3
"""Review the memory model on a finite list of one agent's plain accesses.

Tie the abstract input clauses, prose premises and algorithm steps to
the generated single-agent projection. Cross-thread, host, Synchronize
and read-modify-write events are excluded from the input type.
"""
from dataclasses import dataclass
import hashlib
import re
import sys
from textwrap import dedent

import memory_emit
import race_model
from references import Reader
from source import DIRECTORY, PARAMETER, Algorithm, clauses, read_algorithms
from structured import require
from tc39_proposal import HOST, pins, read_pin, regenerate

FUNDAMENTALS = "sec-memory-model-fundamentals"
CANDIDATE = "sec-candidate-executions"
EVENTS = "sec-event-set"
DATA = "sec-sharedatablockeventset"
EXTERNAL = "sec-hosteventset"
COMPOSE = "sec-composewriteeventbytes"
VALUE = "sec-valueofreadevent"
BYTES = "sec-reads-bytes-from"
FROM = "sec-reads-from"
SYNC = "sec-synchronizes-with"
CHOSEN = "sec-valid-chosen-reads"
COHERENT = "sec-coherent-reads"
TEAR = "sec-tear-free-aligned-reads"
SC = "sec-memory-order"
SECTIONS = (
    FUNDAMENTALS, "sec-agent-event-records", "sec-chosen-value-records", CANDIDATE,
    EVENTS, DATA, EXTERNAL, COMPOSE, VALUE, race_model.AGENT, BYTES, FROM,
    "sec-host-synchronizes-with", SYNC, race_model.HB, CHOSEN, COHERENT, TEAR, SC, race_model.VALID,
)
OUTPUT = DIRECTORY / "read_relation.hthr"
CHECKS = DIRECTORY / "memory_valid.hthr"


def excerpt(text, revision):
    parts = clauses(text, SECTIONS)
    notice = f"<!-- Excerpts from tc39/ecma262@{revision}, spec.html. © Ecma International. See LICENSE-ECMA. -->"
    return "\n\n".join([notice, *(parts[k] for k in SECTIONS)]) + "\n"


PINS = pins("memory",
            "76d49eed748c8f3a05cae24b9a7418e5686e6e2fc92eb635a84592374e540f7f",
            "c87bf07a1f989e44bdf92738bff95b10c788c74e342034228e817b369295d727",
            "5e0dcc32fb0f05c9c331b2f56aa4d67aa63b7d7466d6e2ed9210de6b3e6c5423")


def snapshot(path, raw=None):
    return read_pin(PINS, path, raw, excerpt)


HEADERS = {
    EVENTS: "EventSet ( _execution_: a candidate execution, ): a Set of Memory events",
    DATA: "SharedDataBlockEventSet ( _execution_: a candidate execution, ): a Set of Shared Data Block events",
    EXTERNAL: "HostEventSet ( _execution_: a candidate execution, ): a Set of Memory events",
    COMPOSE: "ComposeWriteEventBytes ( _execution_: a candidate execution, _byteIndex_: a non-negative integer, "
             "_Ws_: a List of either WriteSharedMemory or ReadModifyWriteSharedMemory events, ): a List of byte values",
    VALUE: "ValueOfReadEvent ( _execution_: a candidate execution, "
           "_R_: a ReadSharedMemory or ReadModifyWriteSharedMemory event, ): a List of byte values",
}


def algorithms(text, earlier=False):
    headers = dict(HEADERS)
    if earlier:
        for key in (EVENTS, DATA, EXTERNAL):
            headers[key] = headers[key].split("a Set of ")[0] + "a Set of events"
    return read_algorithms(text, headers=headers, productions={})

READ = "ReadSharedMemory or ReadModifyWriteSharedMemory"
WRITE = "WriteSharedMemory or ReadModifyWriteSharedMemory"
BLOCK = " and has the same [[Block]] as "
NAME = "(" + PARAMETER.pattern + ")"


@dataclass(frozen=True)
class Vocabulary:
    earlier: bool

    @property
    def event(self):
        return "event" if self.earlier else "Memory event"

    @property
    def extent(self):
        return "range" if self.earlier else "memory range"

    @staticmethod
    def location(tail, read):
        if not tail:
            return "Offset"
        require(tail == BLOCK + read, "unexpected condition on range membership")
        return "InBlock"


class Rules(Reader):
    def __init__(self, rule, words):
        super().__init__(rule)
        self.words = words
        self.execution = self.names["_execution_"]

    def local(self, name):
        require(name not in self.bound, f"step {self.index}: duplicate binding {name}")
        self.bound.add(name)
        return name

    def element(self, kind, collection, depth=0):
        name, = self.match(f"For each {kind} {NAME} of " + re.escape(collection + ", do"), depth)
        return self.local(name)

    def event_set(self):
        events = self.bind("an empty Set")
        record = self.element("Agent Events Record", f"{self.execution}.[[EventsRecords]]")
        event = self.element(self.words.event, f"{record}.[[EventList]]", 1)
        self.expect(f"Add {event} to {events}.", 2)
        self.expect(f"Return {events}.")

    def subset(self, shared):
        all_events = f"EventSet({self.execution})"
        data_events = f"SharedDataBlockEventSet({self.execution})"
        if not shared and not self.words.earlier:
            self.expect(f"Return a new Set containing all elements of {all_events} that are not in {data_events}.")
            return
        events = self.bind("an empty Set")
        event = self.element(self.words.event, all_events)
        if shared:
            kind = ("ReadSharedMemory, WriteSharedMemory, or ReadModifyWriteSharedMemory"
                    if self.words.earlier else "Shared Data Block")
            test = f"a {kind} event"
        else:
            test = f"not in {data_events}"
        self.expect(f"If {event} is {test}, add {event} to {events}.", 1)
        self.expect(f"Return {events}.")

    def compose(self):
        address = self.bind(self.names["_byteIndex_"])
        result = self.bind("a new empty List")
        w = self.element("element", self.names["_Ws_"])
        self.expect(f"Assert: {w} has {address} in its {self.words.extent}.", 1)
        index = self.bind(f"{address} - {w}.[[ByteIndex]]", 1)
        self.expect(f"If {w} is a WriteSharedMemory event, then", 1)
        byte = self.bind(f"{w}.[[Payload]][{index}]", 2)
        self.expect("Else,", 1)
        # Check the unreachable RMW arm too, including the join binding.
        self.expect(f"Assert: {w} is a ReadModifyWriteSharedMemory event.", 2)
        prior = self.bind(f"ValueOfReadEvent({self.execution}, {w})", 2)
        modified = self.bind(f"{w}.[[ModifyOp]]({prior}, {w}.[[Payload]])", 2)
        self.expect(f"Let {byte} be {modified}[{index}].", 2)
        self.expect(f"Append {byte} to {result}.", 1)
        self.expect(f"Set {address} to {address} + 1.", 1)
        self.expect(f"Return {result}.")

    def value(self):
        r = self.names["_R_"]
        writes = self.bind(f"reads-bytes-from({r}) in {self.execution}")
        self.expect(f"Assert: {writes} is a List of {WRITE} events with length equal to {r}.[[ElementSize]].")
        self.expect(f"Return ComposeWriteEventBytes({self.execution}, {r}.[[ByteIndex]], {writes}).")

    def chosen(self, r):
        record = self.bind(f"the element of {self.execution}.[[ChosenValues]] whose [[Event]] field is {r}", 1)
        chosen = self.bind(f"{record}.[[ChosenValue]]", 1)
        value = self.bind(f"ValueOfReadEvent({self.execution}, {r})", 1)
        size = self.bind(f"the number of elements in {chosen}", 1)
        length = self.bind(f"the number of elements in {value}", 1)
        self.expect(f"If {size} ≠ {length}, then", 1)
        self.expect("Return *false*.", 2)
        i, = self.match(rf"If {chosen}\[{NAME}\] ≠ {value}\[\1\] for some integer \1 in "
                        + re.escape(f"the interval from 0 (inclusive) to {size} (exclusive), then"), 1)
        self.local(i)
        self.expect("Return *false*.", 2)




    def coherent(self, r):
        ex = self.execution
        writes = self.bind(f"reads-bytes-from({r}) in {ex}", 1)
        location = self.bind(f"{r}.[[ByteIndex]]", 1)
        w = self.element("element", writes, 1)
        self.expect(f"If {r} happens-before {w} in {ex}, then", 2)
        self.expect("Return *false*.", 3)
        v, tail, a, b, c, d = self.match(
            f"If there exists a {WRITE} event {NAME} that has {location} in its {self.words.extent}"
            f"(.*?) such that {NAME} happens-before {NAME} in {ex} and {NAME} happens-before {NAME} in {ex}, then", 2)
        self.local(v)
        self.expect("Return *false*.", 3)
        self.expect(f"Set {location} to {location} + 1.", 2)
        return self.words.location(tail, r), Before.read((w, v, r), a, b), Before.read((w, v, r), c, d)

    def tear_free(self, r):
        ex = self.execution
        equal = f"have equal {self.words.extent}s"
        article = "an" if self.words.earlier else "a"
        kind = self.words.event
        self.expect(f"If {r}.[[NoTear]] is *true*, then", 1)
        self.expect(f"Assert: The remainder of dividing {r}.[[ByteIndex]] by {r}.[[ElementSize]] is 0.", 2)
        w, = self.match(rf"For each {kind} {NAME} such that {r} reads-from \1 in {ex} "
                        r"and \1\.\[\[NoTear\]\] is \*true\*, do", 2)
        self.local(w)
        v, = self.match(rf"If {r} and {w} {equal} and there exists {article} {kind} {NAME} such that "
                        rf"\1 and {w} {equal}, \1\.\[\[NoTear\]\] is \*true\*, {w} and \1 are not the same "
                        rf"Shared Data Block event, and {r} reads-from \1 in {ex}, then", 3)
        self.local(v)
        self.expect("Return *false*.", 4)


def normative(section):
    return re.sub(r"\n+ +<emu-note>.*?</emu-note>", "", dedent(section), flags=re.DOTALL)


def tests(key, section, title, words, method):
    start = (f'<emu-clause id="{key}">\n  <h1>{title}</h1>\n  <p>A candidate execution ')
    predicate = title.lower()
    m = re.fullmatch(re.escape(start) + NAME + re.escape(f" has {predicate} if the following algorithm returns "
                     "*true*.</p>\n  <emu-alg>\n") + r"(.+)\n  </emu-alg>\n</emu-clause>", normative(section), re.S)
    require(m, f"{key}: expected condition and algorithm")
    rule = Algorithm(key, "", tuple(dedent(m[2]).splitlines()), 5, title, ((m[1], "_execution_"),))
    reader = Rules(rule, words)
    r = reader.element(f"{READ} event", f"SharedDataBlockEventSet({reader.execution})")
    result = method(reader, r)
    reader.expect("Return *true*.")
    reader.finish()
    return result


def operations(text, parts, words):
    for op in algorithms(text, words.earlier):
        require(re.fullmatch(r'<emu-clause id="' + op.clause + r'" type="abstract operation">\s*'
                             r'<h1>[^<]*</h1>\s*<dl class="header">\s*</dl>\s*<emu-alg>[^<]+</emu-alg>\s*'
                             r'</emu-clause>', normative(parts[op.clause])), f"{op.clause}: unexpected markup")
        reader = Rules(op, words)
        if op.clause in (DATA, EXTERNAL):
            reader.subset(op.clause == DATA)
        else:
            {EVENTS: reader.event_set, COMPOSE: reader.compose, VALUE: reader.value}[op.clause]()
        reader.finish()


@dataclass(frozen=True)
class Before:
    first: str
    second: str

    @classmethod
    def read(cls, events, a, b):
        names = dict(zip(events, ("w", "v", "r"), strict=True))
        require(len(names) == 3 and a in names and b in names and a != b,
                "expected two distinct events in order test")
        return cls(names[a], names[b])


def prose(key, section, template, words, **patterns):
    """Read a closed prose rule. First uses bind, later uses must agree.

    Keep the list structure and quantifier scopes. Named holes stand for
    conditions translated below, never unexamined source fragments.
    """
    body = " ".join(normative(section).split())
    template = re.sub(r"\bMemory event", words.event, " ".join(template.split())).replace("memory range", words.extent)
    bound = set()
    pieces = []
    for token in re.split(f"({PARAMETER.pattern}|@[a-z]+@)", template):
        if token in bound:
            pieces.append(f"(?P={token})")
        elif PARAMETER.fullmatch(token):
            bound.add(token)
            pieces.append(f"(?P<{token}>{PARAMETER.pattern})")
        elif token.startswith("@"):
            name = token[1:-1]
            pieces.append(f"(?P<{name}>{patterns[name]})")
        else:
            pieces.append(re.escape(token))
    m = re.fullmatch("".join(pieces), body)
    require(m and len({m[n] for n in bound}) == len(bound), f"{key}: unexpected rule or binding")
    return m.groupdict()


def sources(parts, words):
    rule = prose(BYTES, parts[BYTES], """
        <emu-clause id="sec-reads-bytes-from" aoid="reads-bytes-from">
          <h1>reads-bytes-from</h1>
          <p>For a candidate execution _execution_, its <em>reads-bytes-from</em> function is a mathematical
            function mapping Memory events in SharedDataBlockEventSet(_execution_) to Lists of events in
            SharedDataBlockEventSet(_execution_) that satisfies the following conditions.</p>
          <ul>
            <li>
              <p>For each ReadSharedMemory or ReadModifyWriteSharedMemory event _R_ in
                SharedDataBlockEventSet(_execution_), reads-bytes-from(_R_) in _execution_ is a List of length
                _R_.[[ElementSize]] whose elements are WriteSharedMemory or ReadModifyWriteSharedMemory events
                _Ws_ such that all of the following are true.</p>
              <ul>
                <li>Each event _W_ with index _i_ in _Ws_ has _R_.[[ByteIndex]] + _i_ in its memory range@tail@.</li>
                <li>_R_ is not in _Ws_.</li>
              </ul>
            </li>
          </ul>
          <p>A candidate execution always admits a reads-bytes-from function.</p>
        </emu-clause>
        """, words, tail=r"[^<]*")
    prose(FROM, parts[FROM], """
        <emu-clause id="sec-reads-from">
          <h1>reads-from</h1>
          <p>For a candidate execution _execution_, its <dfn>reads-from</dfn> Relation is the least Relation on
            Memory events that satisfies the following.</p>
          <ul>
            <li>For events _R_ and _W_, _R_ reads-from _W_ in _execution_ if
              SharedDataBlockEventSet(_execution_) contains both _R_ and _W_, and reads-bytes-from(_R_) in
              _execution_ contains _W_.</li>
          </ul>
        </emu-clause>
        """, words)
    return words.location(rule["tail"], rule["_R_"])


ORDER = "~[a-z-]+~"


def synchronizes(section, words):
    fields = prose(SYNC, section, """
        <emu-clause id="sec-synchronizes-with">
          <h1>synchronizes-with</h1>
          <p>For a candidate execution _execution_, its <dfn>synchronizes-with</dfn> Relation is the least
            Relation on Memory events that satisfies the following.</p>
          <ul>
            <li>
              For events _R_ and _W_, _W_ synchronizes-with _R_ in _execution_ if _R_ reads-from _W_ in
                _execution_, _R_.[[Order]] is @read@, _W_.[[Order]] is @write@, and _R_ and _W_ have equal
                memory ranges.
            </li>
            <li>
              For each element _eventsRecord_ of _execution_.[[EventsRecords]], the following is true.
              <ul>
                <li>For events _S_ and _Sw_, _S_ synchronizes-with _Sw_ in _execution_ if
                  _eventsRecord_.[[AgentSynchronizesWith]] contains (_S_, _Sw_).</li>
              </ul>
            </li>
            <li>@host@</li>
          </ul>
        </emu-clause>
        """, words, host="[^<]+", read=ORDER, write=ORDER)
    # The last rule binds a fresh pair. In the draft its spelling
    # happens to coincide with that of the agent-specific pair.
    ex = fields["_execution_"]
    m = re.fullmatch(rf"For events {NAME} and {NAME}, \1 synchronizes-with \2 in {ex} if (.+)\.", fields["host"])
    require(m and len({ex, m[1], m[2]}) == 3, f"{SYNC}: unexpected host rule")
    old = f"{ex}.[[HostSynchronizesWith]] contains ({m[1]}, {m[2]})"
    new = f"{m[1]} host-synchronizes-with {m[2]} in {ex}"
    require(m[3] in (old, new), f"{SYNC}: unexpected host condition")
    return fields["read"], fields["write"], m[3] == old


def host_correction(draft_text):
    before, after = HOST.sides(HOST.path.read_bytes())
    old = "_execution_.[[HostSynchronizesWith]] contains (_eventA_, _eventB_)"
    new = "_eventA_ host-synchronizes-with _eventB_ in _execution_"
    require(before.count(old) == 1 and before.replace(old, new) == after, "unexpected #3806 correction")
    require(draft_text.count(after) == 1 and HOST.compare(draft_text.replace(after, before)) == draft_text,
            "#3806 does not match the draft synchronization rule")


@dataclass(frozen=True)
class Condition:
    before: tuple[Before, ...]
    ordered: str
    order: str
    equal: tuple[str, str]


def sequential(section, words):
    fields = prose(SC, section, """
        <emu-clause id="sec-memory-order">
          <h1>Sequentially Consistent Atomics</h1>
          <p>For a candidate execution _execution_, <dfn>is-memory-order-before</dfn> is a strict total order
            of all Memory events in EventSet(_execution_) that satisfies the following.</p>
          <ul>
            <li>For events _E_ and _D_, _E_ is-memory-order-before _D_ in _execution_ if _E_ happens-before _D_
              in _execution_.</li>
            <li>
              <p>For events _R_ and _W_ such that _R_ reads-from _W_ in _execution_, there is no
                WriteSharedMemory or ReadModifyWriteSharedMemory event _V_ in
                SharedDataBlockEventSet(_execution_) such that _V_.[[Order]] is @order@, _W_
                is-memory-order-before _V_ in _execution_, _V_ is-memory-order-before _R_ in _execution_, and
                any of the following conditions are true.</p>
              <ul>
                <li>@sync@</li>
                <li>@write@</li>
                <li>@read@</li>
              </ul>
            </li>
            <li>
              <p>For each WriteSharedMemory or ReadModifyWriteSharedMemory event _W_ in
                SharedDataBlockEventSet(_execution_), if _W_.[[Order]] is ~seq-cst~, then it is not the case
                that there is an infinite number of ReadSharedMemory or ReadModifyWriteSharedMemory events in
                SharedDataBlockEventSet(_execution_) with equal memory range that is memory-order before
                _W_.</p>
            </li>
          </ul>
          <p>A candidate execution has sequentially consistent atomics if it admits an is-memory-order-before
            Relation.</p>
        </emu-clause>
        """, words, order=ORDER, sync="[^<]+", read="[^<]+", write="[^<]+")
    w, v, r, ex = (fields[k] for k in ("_W_", "_V_", "_R_", "_execution_"))
    names = {w: "w", v: "v", r: "r"}
    equal = rf"and {NAME} and {NAME} have equal {words.extent}s\."
    sync = re.fullmatch(f"{w} synchronizes-with {r} in {ex}, " + equal, fields["sync"])
    require(sync and all(a in names for a in sync.groups()), f"{SC}: expected synchronization guard")
    pair = tuple(names[a] for a in sync.groups())

    def condition(line):
        m = re.fullmatch(f"{NAME} happens-before {NAME} and {NAME} happens-before {NAME} in {ex}, "
                         + rf"{NAME}\.\[\[Order\]\] is ({ORDER}), " + equal, line)
        require(m, f"{SC}: unexpected condition {line!r}")
        a, b, c, d, event, order, x, y = m.groups()
        require(event in names and x in names and y in names, f"{SC}: unbound event")
        edges = (Before.read((w, v, r), a, b), Before.read((w, v, r), c, d))
        return Condition(edges, names[event], order, (names[x], names[y]))

    return fields["order"], pair, (condition(fields["write"]), condition(fields["read"]))


def records(parts):
    keys = (FUNDAMENTALS, "sec-agent-event-records", "sec-chosen-value-records", CANDIDATE,
            "sec-host-synchronizes-with")
    context = "\n".join(parts[k] for k in keys)
    return hashlib.sha256(context.encode()).hexdigest()


HOST_FIELD = "sec-candidate-executions has no [[HostSynchronizesWith]] field"


@dataclass(frozen=True)
class Projection:
    source: str
    intervening: str
    lower: Before
    upper: Before
    sync_read: str
    sync_write: str
    order: str
    equal: tuple[str, str]
    conditions: tuple[Condition, Condition]


def read(text):
    parts = clauses(text, SECTIONS)
    ranges = race_model.memory_range(parts[FUNDAMENTALS]).strip()
    race_model.premises(parts, ranges)
    words = Vocabulary(ranges == race_model.RANGE_2025)
    # Retain the scope assumptions verbatim, separately from the
    # expressions translated below. In particular, do not invent a
    # HostSynchronizesWith field of a candidate execution.
    require("[[HostSynchronizesWith]]" not in parts[CANDIDATE], "revisit " + HOST_FIELD)
    digest = records(parts)
    require(digest in {
        "d693be902e5ef71c651bc3621dbe8d27a4cdf2616d1a2b541b62d264411017f3",
        "615397b1ce3b6e119e45a3f84cdb80874c6b6e4d3f545946f43a34190b7bd55b",
        "5c83990a3b71d293d86bcb666e3e7ab48c6d5cb9c02218a46fa766ec67c9f097",
    }, "review the event definitions, record fields and host relation")
    operations(text, parts, words)
    location = sources(parts, words)
    sync_read, sync_write, missing = synchronizes(parts[SYNC], words)
    tests(CHOSEN, parts[CHOSEN], "Valid Chosen Reads", words, Rules.chosen)
    blocking, lower, upper = tests(COHERENT, parts[COHERENT], "Coherent Reads", words, Rules.coherent)
    tests(TEAR, parts[TEAR], "Tear Free Reads", words, Rules.tear_free)
    order, equal, conditions = sequential(parts[SC], words)
    rules = Projection(location, blocking, lower, upper, sync_read, sync_write, order, equal, conditions)
    return rules, HOST_FIELD if missing else None


def generate(rules):
    return {OUTPUT: memory_emit.relations(rules), CHECKS: memory_emit.validity(rules)}


def checked(texts):
    (a, first), (b, second), (c, last) = map(read, texts)
    require(first == second == HOST_FIELD and last is None, "expected #3806 only in the draft")
    host_correction(clauses(texts[2], (SYNC,))[SYNC])
    require(a == b == c, "the single-agent projections disagree between editions")
    return generate(b)


def review(text, *, full=False):
    # The earlier race excerpt alone has the order and validity clauses.
    if not full and all(f'id="{k}"' not in text for k in (BYTES, COHERENT, SC, *HEADERS)):
        return False
    forms = [snapshot(path) for path in PINS]
    projection, diagnostic = read(text)
    require(projection == read(forms[1])[0], "candidate memory rules differ")
    for path, expected in checked(forms).items():
        require(path.read_bytes() == expected.encode(), f"stale {path.name}")
    return diagnostic or "the host relation follows merged #3806"


SUMMARY = ("Five memory algorithms and three validity tests reviewed at three pins. "
           f"2025 and 2026: {HOST_FIELD}. Merged #3806 checked in the draft. "
           "One agent, empty host order, no RMW. Both membership tests use integer offsets.")


if __name__ == "__main__":
    try:
        regenerate(__doc__, PINS, snapshot, checked)
        print(SUMMARY)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
