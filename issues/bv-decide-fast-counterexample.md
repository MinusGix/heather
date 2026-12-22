---
title: bv_decide: try random values before the solver
status: closed
labels: [bitvec,solver,tactics,feature]
area: tactics
created: 2026-11-17
updated: 2026-12-22
---

A false claim pays for evaluating its clauses and running the solver before it fails. The host could first evaluate the predicate at a few random and boundary values (0, all ones, the sign bit) and report a counterexample at once; only claims that survive go to the solver.

Parent: [[lrat-certified-bitvector-decision]].

## Log

- 2026-12-22: Not needed in K1. The elaborator builds the clauses in Rust and asks the solver before it writes any certificate, so a false claim costs only the search.
