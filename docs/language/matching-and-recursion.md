# Pattern Matching and Recursion / Termination

Last updated: **2026-12-05**.

A cohesive guide to Heather's dependent pattern-matching compiler and
well-founded recursion / termination machinery, consolidating the specs in
`docs/language/matching/` and `docs/language/recursion/`.

---

## 1. Dependent Pattern Matching (`docs/language/matching/`)

- **One dependent-match compiler (`matching/dependent-match-compiler-design.md`):**
  All surface `match`, `if`, and `if let` expressions lower through a single
  dependent pattern-matrix compiler onto kernel eliminators (`Case`, `ElimNat`,
  `ElimWf`, `ElimW`, `ElimIWf`, `Out`).
- **Deep patterns & wildcards (`matching/nested-match-patterns-design.md`, `matching/named-patterns-by-field-design.md`):**
  Nested constructor patterns, `_` catch-all arms, and named record-field
  patterns compile cleanly into nested eliminators with exhaustiveness checks.
- **Equation binding & `split` (`matching/match-equation-split-design.md`, `matching/arm-readings-design.md`):**
  `match h: scrut { ... }` binds the scrutinee equation `h : scrut = C(...)` in
  each arm (refining both the goal and hypotheses that mention `scrut`), and
  `split` / `cases h` automate splitting stuck tests.
- **Positional `if let` & `Bool` guard reflection** *(folded from
  `positional-if-let-design.md@794b47cf8` and `bool-guard-reflection-design.md@794b47cf8`)*:
  - `if let Some(x) = v { e1 } else { e2 }` is direct expression sugar for a
    two-arm `match` through the same pattern matrix.
  - `Bool` guard predicates (`Reflects`) bridge executable `Bool` checks and
    propositional hypotheses inside match arms without boilerplate inversion.

---

## 2. Recursion and Termination (`docs/language/recursion/`)

Heather's kernel accepts only total, terminating recursors; the elaborator
compiles surface recursive functions and loops onto them through three routes:

1. **Structural recursion (`recursion/recursion-at-the-top-design.md`):**
   Direct structural descent on a `Nat` or inductive argument compiles against
   `below` / course-of-values (`recursion/course-of-values-recursion-design.md`,
   `recursion/list-course-of-values-design.md`), giving direct definitional
   computation on constructors.
2. **Well-founded measures (`recursion/termination-measures-design.md`):**
   `fn f(...) → T decreases e { ... }` (and `while ... decreases e`, with
   common loop measures auto-inferred) compiles against `Acc` (`docs/inductives/acc-via-w.md`).
   - **Unfolding equations (`recursion/decreases-unfolding-design.md`) &
     functional induction (`docs/tactics/functional-induction-design.md`):**
     The elaborator generates branch equations (`f::True`, `f::False`, …) and
     an induction principle (`f::induct`) so `induct f(...)` / `induct_grind()`
     follows the function's own branching structure.
   - **Discharging decrease obligations** *(folded from
     `stable-termination-labels-design.md@794b47cf8`,
     `termination-local-evidence-design.md@794b47cf8`, and
     `typed-termination-contexts-design.md@794b47cf8`)*:
     - Obligations are discharged automatically via `omega`/`bv_omega`, or
       from local hypotheses in scope (nearest first, checked in an isolated
       elaborator with typed local context covering parameters, `let`s, and
       pattern fields).
     - Manual proofs can attach a stable label to a recursive call
       (`f(k) decreasing lbl`) and discharge it explicitly via `on lbl { ... }`.
3. **Mutual recursion (`recursion/mutual-recursion-design.md`):**
   Mutual declaration groups share a single measure/rank over a tagged sum of
   their argument domains, lowering into one well-founded recursion.
