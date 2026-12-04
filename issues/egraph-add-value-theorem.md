---
title: Prove a hash-consed EGraph::add returns a node of the requested value
status: closed
labels: [stdlib,proofs]
area: tactics
created: 2026-11-02
updated: 2026-12-04
---

`EGraph::add` (`lib/std/data/egraph.hthr`) returns an existing node when one
has the same operator and children. `add_agrees` proves the graph stays
sound, but nothing proves the returned node's value is the one requested
(`den(id) = interp(op, kids.map(den))`), which a client with a fixed
denotation needs after a hash-consed add. Today such a client uses `fresh`.

Wanted: `node_among`'s soundness (a found index holds a node whose operator
`eq_op` accepts and whose children are the requested ones) and from it
`EGraph::add_den`.

## What it assumes from elsewhere
- **[[egraph-library]]** owns the graph and its `Agrees` invariant.

## Log

- 2026-11-05: gardener: cites a file it shares with [[egraph-ematch-soundness]] (`lib/std/data/egraph.hthr`); [[egraph-setoid-path-algebra]] (`lib/std/data/egraph.hthr`).
- 2026-12-04: Done: `EGraph::node_among_sound` (a found index is in the bucket it was given and holds `op` over `kids` for a sound `eq_op`; via `nats_same_sound`), `EGraph::lookup_sound`, and `EGraph::add_den`: under `Agrees` and a sound `eq_op`, `den((g.add(eq_op, op, kids)).id) = interp(op, kids.map(den))`. Its premise for the fresh node (`hn`) is asked only when `g.lookup(eq_op, op, kids) = None`, so a client with a fixed denotation discharges it by computation after a hash-consed add (`readd_den` in lib/_tests/std/data/egraph_tests.hthr). Zero axioms.
