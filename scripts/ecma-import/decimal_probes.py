"""Compare all signed integers from 10**20 to its next binary64 neighbor."""
from dataclasses import dataclass

from probe_results import Probe, bit, prove

START = 10**20
SPAN = 1 << 14


@dataclass(frozen=True)
class Block:
    first: int
    last: int

    def input(self):
        return [self.first, self.last]


def cases():
    for first in range(0, SPAN + 1, 256):
        yield Block(first, min(SPAN, first + 255))


def endpoint(text, sign):
    if text == str(sign * START):
        return False
    if text == str(sign * (START + SPAN)):
        return True
    raise ValueError(f"not an endpoint of this binary64 interval: {text!r}")


def read(record, offset, sign):
    expected = str(sign * (START + offset))
    if not isinstance(record, list) or len(record) != 5 or record[:2] != [expected, expected]:
        raise ValueError(f"expected both decimal spellings of {expected}, got {record!r}")
    direct, parsed = (endpoint(t, sign) for t in record[2:4])
    if record[4] is not (direct == parsed):
        raise ValueError(f"comparison and exact integer results disagree at {expected}")
    return direct, parsed


def observation(rows):
    if not isinstance(rows, list):
        raise ValueError("expected an array of offsets")
    result = []
    for row in rows:
        if not isinstance(row, list) or len(row) != 3 or type(row[0]) is not int:
            raise ValueError(f"bad offset row {row!r}")
        i, pos, neg = row
        pair = read(pos, i, 1)
        if pair != read(neg, i, -1):
            raise ValueError(f"opposite choices for the two signs at {START + i}")
        result.append((i, *pair))
    return result


@dataclass(frozen=True)
class Trace:
    # Last offset (inclusive), direct endpoint, parsed endpoint.
    rows: tuple[tuple[int, bool, bool], ...]

    def term(self):
        terms = [f"Segment::mk({last}, {bit(d)}, {bit(b)})" for last, d, b in self.rows]
        return f"valid(0, [{', '.join(terms)}])"


def compress(blocks, results):
    segments = []
    next_offset = 0
    for block, rows in zip(blocks, results, strict=True):
        if block.first != next_offset or len(rows) != block.last + 1 - block.first:
            raise ValueError(f"missing offsets in block starting at {next_offset}")
        for offset, direct, parsed in rows:
            if offset != next_offset:
                raise ValueError(f"expected offset {next_offset}, got {offset}")
            next_offset += 1
            if segments and segments[-1][1:] == (direct, parsed):
                segments[-1] = (offset, direct, parsed)
            else:
                segments.append((offset, direct, parsed))
                # Even alternating choices can split only the nine offsets
                # 8191..8199. Bound the proof size on malformed observations.
                if len(segments) > 11:
                    raise ValueError(f"more than 11 segments by offset {offset}")
    if next_offset != SPAN + 1:
        raise ValueError(f"only checked through offset {next_offset - 1}")
    return Trace(tuple(segments))


def certificate(trace):
    first = "0"
    yield "    {"
    for last, direct, parsed in trace.rows:
        d = f"8193 <= {first}" if direct else f"{last} <= 8192"
        b = f"8191 <= {first}" if parsed else f"{last} <= 8199"
        yield f"        segment({first}, {last}, {bit(direct)}, {bit(parsed)}, by omega,"
        yield f"            leb_true((by omega: {d})), leb_true((by omega: {b})),"
        first = f"Succ({last})"
    yield "        end" + ")" * len(trace.rows)
    yield "    }"


DECIMAL = Probe("decgap_trials", "decgap", "decimal_samples", "DecimalTrial", certificate=certificate)


def check(blocks, answers, replay):
    traces = {}
    for engine, rows in answers.items():
        trace = compress(blocks, rows)
        traces.setdefault(trace, []).append(engine)
    for trace, engines in traces.items():
        print(f"{', '.join(engines)}: {2 * (SPAN + 1)} signed inputs, segments {trace.rows}", flush=True)
    # Check the entire distinct trace. Validity requires a partition of
    # the full interval and both endpoint constraints on every segment.
    # DecimalTrial::table uses this one table to select the policy.
    prove(DECIMAL, [(trace, "true") for trace in traces], [], replay)
