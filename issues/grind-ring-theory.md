---
title: grind: ring as a second theory beside omega
status: open
labels: [tactics,grind]
area: tactics
milestone: [tac-general]
created: 2026-12-01
updated: 2026-12-01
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
