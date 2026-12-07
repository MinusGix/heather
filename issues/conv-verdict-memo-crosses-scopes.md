---
title: Key conversion's verdict memo by the scope it is read in (shared binder bodies prove False)
status: closed
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-07
---

Conversion on the value machine memoizes its verdict per closure pair
(`Conv::tm`, keyed by `Dom::tm_memo_key` in `crates/kernel/src/conv/dom/values.rs`).
The key named the two closures, Ψ's length and the layer, and not the scope
the pair is read in. A closure does not name that scope either: a binder body
is one closure whatever its binder is typed at, because the binder's type
comes from the reader, off a sibling field of the former (`case`'s two
branches, a `«Σ»` code's first component). And `ValueArena::tm_syn` interns
closures of a shared `Rc<Term>` body by `(scope, environment, body pointer)`,
so the bodies of two such fields are one closure when they are one shared
node.

So a verdict reached under one binder type was replayed under another. At
`Unit` conversion answers by irrelevance without reading either side, which
makes any two bodies "equal" there:

```
A := Π(_ : Nat). Unit        B := Π(_ : Nat). Nat
M[z] := El(case(_. Ty 0; A; B; _. «Unit»; _. «Nat»; z))
L s := case(z. M; A; B; x. x 0; y. y 0; s)       -- both branches one Rc
R s := case(z. M; A; B; x. x 1; y. y 1; s)       -- both branches one Rc
```

Comparing `L s` with `R s` for a variable `s : A + B` compares the left
branches at `Unit` (equal, by irrelevance), records the verdict for the
closure pair, and replays it for the right branches, which are at `Nat` and
differ. `λ s. refl(L s) : Π s. Id(M[s]; L s; R s)` was accepted, its instance
at `inr(λn. n)` is a closed proof of `Id(Nat; 0; 1)` in the empty Ψ and Γ,
and `J` along it into `y. El(elim_Nat(y; «Unit»; «Empty»))` is a closed
inhabitant of `Empty`. The rewriter oracle (`conv::oracle`) refuses the pair,
and so did the machine when the two branches were separate allocations of the
same syntax: a kernel verdict depended on `Rc` sharing.

A second trigger with no `case`: two `«Σ»` codes whose bodies are one shared
node under first components of different types.

Reach: `check_term` on hand-built terms. No surface program was found that
makes the elaborator share a node between two binder bodies at different
binder types (probes in one file and across a `--cache` image replay were
both refused by the unfixed kernel). The image writer hash-conses
structurally equal subterms (`Share` in `crates/elab/src/module_image.rs`:
"Equal means structurally equal, not the same allocation"), so a replayed
module is a plausible way for two equal branch bodies to become one node;
that route was not closed off by anything but luck.

Fix: the scope id (`conv::Env::scope_id`, fresh at every binder or telescope
push and every change of Γ) is part of the memo key, so a verdict is a fact
about a pair in one scope. Regression tests:
`crates/kernel/tests/conv_memo_scopes.rs` (the neutral pair, the closed proof
of `0 = 1`, the closed inhabitant of `Empty`, the unshared control, the `«Σ»`
trigger).

Cost shape: a pair re-read under a re-pushed binder no longer hits (each push
is a fresh id). If a workload shows it, the id could be made structural for
`push_entry` (parent id, entry type) so two pushes of one type under one
scope share verdicts; not done, because no measurement asked for it.

Found by [[kernel-soundness-review]].

## Log

- 2026-12-07: Fixed: `Env::scope_id` is in `Values::tm_memo_key`; regression tests in `crates/kernel/tests/conv_memo_scopes.rs` fail without it (4 of 5; the fifth is the unshared control).
