---
title: "`ground` computes a call away before it uses the fact about it"
status: closed
labels: [tactics,ground]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2027-01-01
---

This checks:

    import std::core;
    import std::tactic::ground;
    theorem t(P: Type, b: Bool, no: ¬P, h: b = true ↔ P): b = false { by ground(no, h) }

The same with a call in place of `b` doesn't:

    import std::graph::reach;
    import std::tactic::ground;
    theorem u<V: Compare>(g: Graph<V>, a, b: V, no: ¬Reaches(g, a, b)): g.reach(a).has(b) = false { by ground(no, g.has_reach(a, b)) }

`ground` opens `g.reach(a)` and `has`, and then splits on the elements of a list that it knows nothing about, one after the other. The fact
`g.has_reach(a, b)` says all that there is to know about `g.reach(a).has(b)`, and is never used.

In `lib/std/graph` this happens with every function that has a theorem saying what it is. The proofs go around it in three ways: `rw(law); by ground(…)`, a `have` with the
call on its left side, or `Condition::is_false(_, λ h => …)`.

A likely repair: if a call, or a term with it inside, is a side of an equation that was given, treat it as a name and don't open it. If that isn't enough, open it and try again.

Related: [[ground-functions-as-arms]].

## Done when

`u` checks.

## Checked 2027-01-01

The original `u` already checks at `1ab363b1e600165c73351bb27f336e1a42542938` on master (35,876 elaborator steps and 2,313 kernel steps). It also checks on the Wave A branch (34,975 and 2,289). Both checks used the imports above and `scripts/capped target/release/heather check --root lib --profile <file> <source>`. No change to the graph library was needed.
