---
title: Refusals that only the old test suite checked
status: open
labels: [testing, soundness, lost-in-cutover]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

Most of the old test suite asked the checker to accept something. An important part asked it to refuse: 1,428 marked
places in `lib/_tests` and hundreds of tests in Rust. The checker of today refuses the cases below, tried on 2026-12-24 with
one file each, but no test holds it to that. A change that lets one through would go unnoticed.

**No test at all**

| Case | Today's answer |
| --- | --- |
| `match s { sq(a) => a }` on a `Squash(A)` | "expected inductive" |
| `s` where an `A` is wanted, `s: Squash(A)` | "type mismatch" |
| every proof of `x = x` is `Refl()` | "type mismatch" |
| `x = y` from `SEq(A, x, y)` by `Refl()` | "proves an equality only when both sides compute …" |
| `inductive Bad { Mk(f: (Bad → Nat) → Nat) }`, and the same through a `mutual` block | "unknown name `Bad`", which is true of the lookup and no help |
| `coinductive S { head: Nat, f: S → Nat }` | "unknown name `S`" |
| `match` on a `coinductive` value | "expected inductive" |
| `match f(n) { … }` inside `f(n)`, with `decreases n` | "decreases proof failed" |
| a self-call whose own result is the evidence that it is smaller | "decreases proof failed" |
| `decreases (m, n)` | "decreases measure must have type Nat" |
| an instance for `C<A>` that needs `C<List<A>>`, or two that need each other | "no instance" |
| `f(x: Nat, x: Nat)` | "bad parameter", at the whole declaration |
| a file with bytes that aren't UTF-8 | "stream did not contain valid UTF-8", without a place |

**The reason isn't tested**

- `linarith` with an argument that proves something else, or an unknown name. Both are refused well.
- `omega` on a false claim about fields of a struct, behind a `let`, behind a defined proposition, or with a
  second variable of the same name. All four give a counterexample.
- After a parameter `{ n: Nat }` is renamed in a module, a cached caller that wrote `n := 1` is checked again and refused.
- A changed key of the cache (`KEY` in `crates/k1-modules/src/lib.rs`) makes old results invisible.
- With errors in several modules, the same one is reported first however many threads run ([[check-reports-every-error]]).

A false claim belongs in the library as a `¬` theorem. For the rest, a place in a `.hthr` file would be
best ([[failing-blocks-in-language]]). Until that exists, `crates/k1-cli/tests/diagnostics.rs` is a good
home, and each test names the message ([[refusal-tests-pin-their-reason]]).

## Done when

Each row is a test that names the reason, and the messages for `Bad`, `S` and a repeated parameter say what is wrong.

Old tests to take cases from: `git show legacy-final-2026-12:crates/elab/tests/squash.rs`, and beside it `inductive_tier1.rs`,
`codata.rs`, `termination_measures.rs`, `termination_local_evidence.rs`, `algebraic_theory_composition.rs`,
`omega_fact_arguments.rs`.
