---
title: grind: ring as a second theory beside omega
status: closed
labels: [tactics,grind]
area: tactics
milestone: [tac-general]
created: 2026-12-01
updated: 2026-12-02
---

grind's theory exchange (docs/tactics/grind-design.md §17) has one theory,
`omega`: linear arithmetic at `Nat` and `Int`. A commutative-ring identity
between two classes' arguments (`f((a + b) * c) = f(a * c + b * c)`) is
`ring`'s, and the same exchange would carry it: ask `ring` the argument
pair's equation, and an identity it proves comes back as an edge.

What it needs:

- a host request like `Arith` (`lib/std/tactic/tactic.hthr`,
  `Host::arith_request` in `crates/elab/src/host.rs`) that elaborates `ring`
  at a goal handle, with facts if `ring(h, …)` should substitute them;
- `theory_pass` in `lib/std/tactic/grind.hthr` asking it for each argument
  pair `omega` did not prove (a nonlinear pair `omega` refuses), behind a
  lookup that `ring` is loaded, as `theory_carriers` does for `omega`;
- probes beside `lib/_tests/std/tactic/grind_theory_tests.hthr`, with a
  control (a false identity) and the cost of a failing pair measured, since
  every stuck run would then ask both deciders.

Done when `f((a + b) * c) = f(a * c + b * c)` closes by `grind()` with
`ring` loaded, and a non-identity stays apart with the exchange's line in
the report.

## Log

- 2026-12-02: Landed (docs/tactics/grind-design.md §17.1). A host request `RingEq(goal, facts)` (not `Ring`, which would shadow the `Ring` class in every module importing `tactic`) (request 44 after the merge with master's `Modes`/`ReturnView`, `Host::arith_request` with `Decider::Ring`) elaborates `ring(h, …)` at a goal handle, keeping the facts that are equations at the goal's carrier. In the exchange, a pair `omega` refused or did not prove, at Nat/Int, with a side that mentions `Nat::mul`/`Int::mul`, is asked of `ring` where `ring::RingExpr::sound` is loaded; a proof is an edge named `ring`. Probes in lib/_tests/std/tactic/grind_ring_tests.hthr: `distrib_cong` (`f((a + b) * c) = f(a * c + b * c)` by `grind()`), `int_square_cong`, `graph_to_ring`, `omega_and_ring`, `distrib_cong_report`; controls `not_identity` (stays apart, report carries "ring: proved no identity between two classes' arguments (2 pairs asked: …)") and `linear_not_asked`; `distrib_without_ring` in grind_theory_tests. Cost by shape: ring is asked at most once per pair the product filter lets through (≤ 24 a pass, two passes); grind_tests' 21 failing probes with ring imported ask it nothing; without the filter a two-place goal with seven carrier equations asked ring every refused pair (~50 multiplier searches), with it about a quarter. Left (doc's Not done): the goal and lemma premises are not asked of ring; the filter reads the pair's nodes, not their classes; class carriers (BitVec) are not asked. Closing.
