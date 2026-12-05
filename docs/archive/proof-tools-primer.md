# Proof Tools Primer

> **Archived (2026-12-05):** Superseded by [`docs/proof-guide.md`](../proof-guide.md).

A concise reference to the surface constructs and tactics Heather already has
for writing short, readable proofs. Read alongside `docs/proof-patterns.md`
(what checks cheaply) and `docs/library/program-and-proof-style.md` (how
definitions and proofs should read).

## 1. Bindings and structure

- **`have x = e;` vs `let x = e;`** (`docs/language/have-design.md`)
  - `let` is a transparent alias: conversion unfolds it, and every occurrence
    re-checks its body. Use `let` for **data** that later proofs must unfold
    (e.g. `let s1 = s.push(v);`).
  - `have` is an opaque local binder: conversion never unfolds it. Use `have`
    for **proof witnesses and lemma results** so large terms are checked once.
- **`section(...) { ... }`** (`docs/language/sections-design.md`)
  - Splices a shared leading parameter list into every declaration inside the
    block (pure parser sugar — calls outside are unchanged). Use it when 3+
    theorems repeat a long context (`tys, strs, sl, h0, act, ...`).
- **Named arguments and record update** (`docs/language/named-arguments-design.md`,
  `docs/language/surface-records.md` §6.2)
  - Construct records with named arguments: `InvAt(wf := ..., coded := ...)`
    rather than 20-argument positional calls (prefer `Rec(f := v)` over braced
    `Rec { f: v }`, which is being retired in [[retire-braced-record-literal]]).
  - Copy unchanged fields of a same-type record with `s with { field = val }`.
  - Destructure with `let { a, b } = r;` rather than nested `.right.right.left`
    chains; prefer tiny named records over 5-deep `∧` tuples.

## 2. Equations and rewriting

- **`rewrite(e1, e2, ..., pf)`** (`docs/tactics/equation-rewrite-design.md`)
  - Rewrites the goal along one or more equality proofs (`sym(e)` to go
    right-to-left) without writing `j(..., λ x _ => <whole goal>, ...)` by
    hand. Reach for `rewrite` before raw `j`.
- **`calc { a = b := p1, = c := p2, = d := p3 }`**
  (`docs/tactics/calc-equational-chains-design.md`,
  `docs/tactics/calc-order-chains.md`)
  - Flat equational or order chains (`=`, `≈`, `<=`, `<`) instead of nested
    `trans(p1, trans(p2, ...))`.
- **`simp_only(l1, ..., ln)` and `by simp()`** (`docs/tactics/simp-design.md`,
  `lib/std/tactic/simp.hthr`)
  - `simp_only(l1, ..., ln)` normalizes both sides using exactly the listed
    laws (preferred in `lib/` because it is pinned). Supports `then := e`,
    `using := h`, `discharge := e`.
  - `by simp()` / `by simp(extra := [h])` uses registered type default sets
    (`List::shape`, `Nat::arith`, etc.).
  - `simp_show(...)` prints the normal form and blocked laws for debugging
    (never closes a goal).
- **`by grind()` / `by grind_with([e1, ...])` / `by grind_using(["List::..."], [...])`**
  (`docs/tactics/grind-design.md`, `lib/std/tactic/grind.hthr`)
  - Congruence closure + e-matching over equations in scope and supplied hints.

## 3. Case splits and matching

- **Equation-binding `match`** (`docs/language/matching/`)
  - `match h: expr { Ctor(x) => ... }` binds `h : expr = Ctor(x)` in each arm
    and refines hypotheses whose head is stuck on `expr` (including under
    defined calls, [[case-split-refines-hypotheses-under-calls]]) — try bare
    `match h: e { ... }` before writing an explicit `as λ ... => ...` motive.
  - Note: a `match` on a recursive theorem's parameter cannot use deep patterns
    (match the nested constructor inside the arm instead).
- **CPS eliminators for `Option::and_then` chains**
  - Rather than chaining 5 `opt_and_then_some` existentials inline, write one
    small CPS helper `foo_elim(h, λ a b c ha hb hc => ...)` that unpacks the
    whole chain once.

## 4. Domain decision procedures

- **Linear arithmetic: `omega` / `omega(h1, h2)`** (`lib/std/tactic/omega.hthr`)
  - Closes `Nat`/`Int` linear inequalities and equalities. Passing explicit
    facts `omega(h1, h2)` keeps the search small and fast.
  - Current caveat ([[omega-nested-lambda-aux-context-error]]): avoid calling
    `omega` inside a nested lambda inside a large proof; call a tiny top-level
    arithmetic lemma instead.
- **Bitvectors: `bv_omega` / `bv_decide`** (`lib/std/tactic/bv_omega.hthr`,
  `lib/std/tactic/bv_decide.hthr`)
  - Linear bitvector arithmetic (`bv_omega`) and SAT-certified bitblasting
    (`bv_decide`).
- **Sets & list membership: `by sets()`** (`lib/std/tactic/set_tactic.hthr`)
  - Decides `Mem`, `.has`, `++`, `filter`, `within`, `disjoint`, and boolean
    membership combinations over any `DecSet` carrier (import `dec_set` beside
    `set_tactic`).
- **Algebra & numbers: `ring`, `linarith`, `norm_num`, `mono`, `wlog`**
  (`lib/std/tactic/`): polynomial identities (`ring`), ordered-ring linear
  arithmetic (`linarith`), closed numeric expressions (`norm_num`), monotone
  steps (`mono`), symmetric case collapse (`wlog`).
- **Closed verdicts: `refl`, `trivial`, `decide`**
  - Closed `b = True` closes by `refl`; closed `b.IsTrue()` by `trivial` or
    `decide`. Never compare two large separately computed values by `refl`
    (see `docs/proof-patterns.md` §1).
