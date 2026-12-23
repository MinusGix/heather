---
title: A universe mismatch from `<α>` is reported as "K1 rejected declaration"
status: open
labels: [elaborator,diagnostics]
area: language
created: 2026-12-22
updated: 2026-12-22
---

A theorem or function that is general in a type and uses a definition that takes only a `Sort` fails
with `K1 rejected declaration` and no reason:

    fn Act(α: Sort) → Sort { Nat → α }
    fn pure<α>(a: α) → Act(α) { |n| a }
    fn q<α>(a: α, n: Nat) → α { pure(a)(n) }

`<α>` lets `α` be in any universe, but `Act(α)` needs `α: Sort`. With `{ α: Sort }` in place of `<α>`
it is accepted, and so is `q<α>` if `pure` has the result type `Nat → α`. The declaration of `pure`
itself passes.

Wanted: an error at `pure(a)` that names the universes, or a level for `α` that is solved to fit.
The kernel's refusal should also say what it refused.

Found in `lib/x86/Thread`, where it cost several hand-made copies of general lemmas.
