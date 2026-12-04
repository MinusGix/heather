---
title: Abstract answers a constant λ for a constructor field read through the encoding
status: closed
labels: [tactics,host]
area: tactics
created: 2026-12-04
updated: 2026-12-04
---

`Abstract(h, x)` (`Host::abstract_request`) takes its local-position path
whenever `x`'s root is a local of the goal's context, even when `x` is not
that local but a projection of it. A constructor field read off a split's
payload is such a term: `Arg(i)` in a `Cases` branch is the encoding
`inl(p)` of the payload local `p`, and its field `i` is `fst(snd(p))`.
Abstracting that field from the value then renames `p`, finds no occurrence
of the field, and answers the constant function `λ z. inl(p)` — silently.
A `cong` over that motive states `Arg(i) = Arg(i)`, and the caller only
learns it when a later `trans` fails to unify.

Found while building the blackboard core's constructor congruence
(`crates/elab/src/blackboard.rs`, docs/tactics/blackboard-solvers-design.md
§6). Worked around there by proving constructor congruence over the
constructor as a function of its fields (`Ctors`' `ctor`), which conversion
relates to the encoding by β and Σ-η; the rewrite route also refuses a
motive that does not bind its parameter (`Engine::binds`).

## What would fix it

- `Abstract` refuses (or says so) when the abstraction finds no occurrence
  of a term that is not itself a local, rather than answering a constant λ;
  or
- abstracting a field of a constructor value rebuilds the value around `z`
  (`Type::abstract_local_with`, as
  `docs/elaborator/goal-motive-synthesis-design.md` §5 does for goals).

## Log

- 2026-12-04: Rechecked after #898: the field read takes the non-local path, whose payload η-expansion now finds the field in `inl(p)`, so the goal's motive binds it. The silent constant is gone too: `Host::abstract_request` refuses where the field read's root local is mentioned by the term but no occurrence of the field is found (a term that does not mention the local at all still gets the honest constant, which `bv_decide`'s nested atoms rely on). Test: `tactic_splits::abstract_of_a_payload_field`.
