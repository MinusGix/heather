---
title: Unfolding equations for the members of a mutual-recursion group
status: closed
labels: [frontend,elaboration,proofs]
area: language
created: 2026-09-05
updated: 2026-12-13
---



Residue of [[mutual-recursion-declarations]] (landed 2026-09-05,
docs/language/recursion/mutual-recursion-design.md §6). A group member gets no `f_unfold`; a
citation reports the deferral through `unfold_refusals`. What it needs, per
§6: `g#ext` with one hypothesis per product component, and bound
irrelevance for `f#grp_rec` as a tuple-level equality (`pair::pair_ext`
applied N-1 times, all N `#ext`s in the `Succ`/`Succ` case). The customer
does not pay yet: the parser's bodies are outside the companion walk's
fragment anyway ([[unfolding-computed-scrutinee]], and a `let` whose
right-hand side holds a call). A neutral-argument *equation* about a member
(`parse_atom(Cons(t, rest)) = parse_expr(rest)`) is what this would supply.

## What it assumes from elsewhere
- **[[decreases-unfolding-equations]]** owns the singleton companions.
  Assumed here: only their shape (`#ext`/`#irrel`/`_unfold`).

## Resolution (2026-12-13)
Implemented `measure::companions_group` and wired it into `elab_measure_group`
(`docs/language/recursion/mutual-recursion-design.md` §6):
- Per-member extensionality `g_i#ext` takes `g1, g2 : f#grp(k)` and `N`
  per-component extensionality hypotheses `__dec_hg_0, …, __dec_hg_{N-1}`.
- Tuple-level bound irrelevance `f#grp_rec#irrel` returns a right-nested
  `pair::Pair` of the `N` component equalities `CompEq_i(z, w)`, proved by
  `Nat` induction on `z` and case split on `w` with no `funext` or
  `Pair::ext` needed.
- Per-member `g_i_unfold` (also cited as `g_i::unfold`, plus branch equations
  `g_i::<Arm>` when built) is generated from the same `Respell` walk, closing
  sibling calls via `f#grp_rec#irrel(m_i, Succ(m_j[ȳ])).<proj_j>(…)`.
- Companions are best-effort and gated inline inside a `session_transaction`
  at kernel pool width 1; bodies outside the walk's fragment (such as a call
  under a `λ` in `docs/showcase/calc_parser.hthr`) roll back cleanly and
  record a diagnostic refusal on every member's `_unfold` name.
- Acceptance tests in `crates/elab/tests/group_unfolding.rs` (2-member,
  3-member, same-measure rank-ordered including `parse_atom(Cons(t, rest)) =
  parse_expr(rest)`, `if`/branch equations, polymorphic `<A>`, qualified
  members, heterogeneous telescopes, non-tail `let`, labeled `decreasing`, and
  graceful fallbacks).
