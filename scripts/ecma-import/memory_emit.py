"""Emit the ordinary read and write fragment of the memory model."""
from shared_allocation import ORDERS
from source import REVISION
from structured import require


def earlier(edge):
    names = {"w": "t.source(r, j)", "v": "v", "r": "r"}
    return f"{names[edge.first]} < {names[edge.second]}"


def relations(rules):
    policy = "    // Each location test is read independently."
    if rules.source == rules.intervening == "Offset":
        policy = ("    // Reading the two membership tests as membership in the set\n"
                  "    // of integer offsets, without adding a test of block identity.")
    return f"""// Single-agent projection of tc39/ecma262@{REVISION}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/memory_model.py --write.
import self::memory_trace;

namespace Memory {{
{policy}
    fn literal → Policy {{ Policy::mk({rules.source}, {rules.intervening}) }}

    // sec-reads-bytes-from. Each read has one source per byte.
    fn sources(t: Line, r: ℕ) → List<ℕ> {{
        if t.event(r).writing() {{ [] }} else {{ at(t, r).size.range().map(t.source(r)) }}
    }}

    fn Sources(t: Line, p: Location) → Sort {{
        ∀ r: ℕ, Read(t, r) → ∀ j < at(t, r).size,
            Write(t, t.source(r, j)) ∧ CoversByte(p, t, r, j, t.source(r, j)) ∧ r ≠ t.source(r, j)
    }}

    // sec-reads-from. Membership is an occurrence in the source list.
    fn From(t: Line, r, w: ℕ) → Sort {{
        Read(t, r) ∧ ∃ j: ℕ, j < at(t, r).size ∧ t.source(r, j) = w
    }}

    // sec-composewriteeventbytes. Only the WriteSharedMemory arm is
    // reachable in a line of ordinary reads and writes. A read event
    // used as a source is invalid. Check each payload index.
    fn byte_from(t: Line, w, address: ℕ) → Option<u8> {{
        if Nat::le_bool(t.count, w) {{
            None
        }} else {{
            match t.event(w) {{
                ReadSharedMemory(_) => None,
                WriteSharedMemory(a, bytes) =>
                    if Nat::le_bool(a.index, address) && Nat::le_bool(Succ(address), a.index + a.size) {{
                        bytes.get(address - a.index)
                    }} else {{
                        None
                    }},
            }}
        }}
    }}

    fn compose(t: Line, first: ℕ, writes: List<ℕ>) → Option<List<u8>> {{
        match writes generalizing (first) {{
            [] => Some([]),
            [w, ..rest] with (ih) => {{
                let b <- byte_from(t, w, first);
                let bs <- ih(first + 1);
                Some([b, ..bs])
            }},
        }}
    }}

    // sec-valueofreadevent
    fn value(t: Line, r: ℕ) → Option<List<u8>> {{
        compose(t, at(t, r).index, sources(t, r))
    }}

    // sec-valid-chosen-reads. List equality checks length and contents.
    fn ValidChosen(t: Line) → Sort {{
        ∀ r: ℕ, Read(t, r) → value(t, r) = Some(t.chosen(r))
    }}

    // sec-coherent-reads. Positions are happens-before ranks in a
    // single agent. A write in the open interval blocks the source.
    fn Coherent(t: Line, p: Location) → Sort {{
        ∀ r: ℕ, Read(t, r) → ∀ j < at(t, r).size,
            ¬(r < t.source(r, j))
                ∧ ¬(∃ v: ℕ, Write(t, v)
                    ∧ CoversByte(p, t, r, j, v)
                    ∧ {earlier(rules.lower)}
                    ∧ {earlier(rules.upper)})
    }}

    // sec-tear-free-aligned-reads
    fn TearFree(t: Line) → Sort {{
        ∀ r: ℕ, Read(t, r)
            → at(t, r).no_tear = true
            → at(t, r).index % at(t, r).size = 0
                ∧ ∀ w: ℕ, From(t, r, w)
                    → at(t, w).no_tear = true
                    → RaceCheck::equal(at(t, r), at(t, w)) = true
                    → ¬(∃ v: ℕ, RaceCheck::equal(at(t, v), at(t, w)) = true
                        ∧ at(t, v).no_tear = true
                        ∧ w ≠ v
                        ∧ From(t, r, v))
    }}
}}
"""


def order(name):
    require(name in ORDERS, f"unsupported order {name}")
    return ORDERS[name]


def same(pair):
    return f"Equal(t, {pair[0]}, {pair[1]})"


def condition(case):
    terms = [f"{edge.first} < {edge.second}" for edge in case.before]
    terms.extend((f"at(t, {case.ordered}).order = {order(case.order)}", same(case.equal)))
    return " ∧ ".join(terms)


def validity(rules):
    a, b = rules.conditions
    return f"""// Single-agent projection of tc39/ecma262@{REVISION}.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/memory_model.py --write.
import self::read_relation;

namespace Memory {{
    // sec-synchronizes-with. There are no agent- or host-added
    // synchronization edges in this fragment. Only the first rule acts.
    fn Sync(t: Line, w, r: ℕ) → Sort {{
        From(t, r, w)
            ∧ at(t, r).order = {order(rules.sync_read)}
            ∧ at(t, w).order = {order(rules.sync_write)}
            ∧ RaceCheck::equal(at(t, r), at(t, w)) = true
    }}

    fn InitEdge(t: Line, i, j: ℕ) → Sort {{
        at(t, i).order = OrderInit ∧ RaceCheck::overlap(at(t, i), at(t, j)) = true
    }}

    // sec-happens-before. The transitive closure is characterized
    // in memory_order.hthr for a single agent.
    fn Edge(t: Line, i, j: ℕ) → Sort {{
        i < j ∨ Sync(t, i, j) ∨ InitEdge(t, i, j)
    }}

    fn Ordered(t: Line) → Sort {{
        ∀ i < t.count, ∀ j < t.count, Edge(t, i, j) → i < j
    }}

    fn Equal(t: Line, i, j: ℕ) → Sort {{ RaceCheck::equal(at(t, i), at(t, j)) = true }}

    // sec-memory-order. The line is finite, so no write can be
    // preceded by infinitely many reads. Its order extends agent order.
    fn Forbidden(t: Line, r, w, v: ℕ) → Sort {{
        Write(t, v) ∧ at(t, v).order = {order(rules.order)} ∧ w < v ∧ v < r ∧ (
            (Sync(t, w, r) ∧ {same(rules.equal)})
                ∨ ({condition(a)})
                ∨ ({condition(b)})
        )
    }}

    fn Sequential(t: Line) → Sort {{
        ∀ r, w: ℕ, From(t, r, w) → ¬(∃ v: ℕ, Forbidden(t, r, w, v))
    }}

    // sec-valid-executions, relative to a well-formed candidate
    // and the host supplying the empty order on an empty host set.
    struct Valid(t: Line, p: Policy) {{
        sources: Sources(t, p.source),
        order: Ordered(t),
        chosen: ValidChosen(t),
        coherent: Coherent(t, p.intervening),
        tear_free: TearFree(t),
        sequential: Sequential(t),
    }}
}}
"""
