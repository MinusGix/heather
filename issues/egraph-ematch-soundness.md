---
title: e-graph: prove e-matching sound against the denotation
status: closed
labels: [tactics,proofs]
area: tactics
milestone: [tac-general]
created: 2026-11-02
updated: 2026-12-04
---

The e-graph library's e-matching (`EGraph::ematch`, `lib/std/data/egraph.hthr`,
[[grind-e-matching]]) has no theorem yet. grind does not need one (each
instance is the lemma applied to terms, and the kernel checks the proof),
but a client that acts on matches with no checker after it (a compiler's
rewrite rules over value-numbered code, [[egraph-library]]'s other
customers) wants: every substitution `ematch_at(test, table, p, n)` returns
makes the pattern's denotation equal the node's.

Statement sketch, over the denotation `den` and interpretation `interp` of
the soundness section, given `g.Agrees(den, interp)`:

- a pattern denotation `PatDen(p, σ, i)` (fuel-bounded over the items, a
  variable read through `σ` and `den`);
- `test` sound: `test(q, op, s) = Some(s2)` implies `qinterp(q) = interp(op)`
  on the children and `s2` extends `s`;
- `table` is `g.class_table()` (its members are in their class);
- conclusion: for `s` in `ematch_at(…, n)`, `PatDen(p, s, p.root) = den(n)`.

Completeness (every instance found) is not wanted: grind's report only
lists what was matched.

## Log

- 2026-11-05: gardener: cites a file it shares with [[egraph-add-value-theorem]] (`lib/std/data/egraph.hthr`); [[egraph-setoid-path-algebra]] (`lib/std/data/egraph.hthr`).
- 2026-12-04: Done: `PatDen(qinterp, den, p, s, i)` (lib/std/data/egraph.hthr) is the pattern's value by the steps e-matching takes, with `ematch_at`'s fuel; `TestSound` is the sketch's `test` premise (`qinterp(q) = interp(op)`, `s2` extends `s`). `Agrees` says nothing of `class_rows`, so the table premise is a new invariant `EGraph::RowsAgree` (each row's members have the row's class's value, and the rows run alongside the nodes), kept by `empty`, `add`, `union`, and `close` (`empty_rows` … `close_rows`). Theorems: `EGraph::ematch_at_sound` (any table with `TableAgrees`), `EGraph::ematch_at_den` (over `g.class_table()`), and `EGraph::ematch_den` (every `EMatched` of `ematch`): `PatDen(…, m.s, p.root) = Some(den(m.root))`. Pinned by `ematch_reads_root` in lib/_tests/std/data/egraph_tests.hthr. Zero axioms.
