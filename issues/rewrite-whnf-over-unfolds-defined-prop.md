---
title: rewrite over-unfolds defined propositions and equation lhs in expose
status: closed
labels: [frontend, tactics]
area: tactics
created: 2026-12-08
updated: 2026-12-08
---

`rewrite(h, e)` (and statement-form `rewrite h; e`) fails when the goal is a
defined proposition or wrapper (`spec fn SlotFull(ctrl, g, lane) → Type { ctrl_byte_at(ctrl, g, lane) < 0x80 }`)
whose one-step δ-unfolding exposes the equation's left side (`ctrl_byte_at(...)`),
because `rewrite_motive` falls back straight from the goal as written to
`matching::expose` (`crates/elab/src/rewrite.rs:285-291`), which runs full
`whnf`.

Full `whnf` does not stop after unfolding `SlotFull` to
`ctrl_byte_at(ctrl, g, lane) < 0x80`: it keeps reducing `BitVec::lt` → `Nat::lt`
→ `BitVec::toNat` → `ctrl_byte_at` itself into `Option::unwrap_or(List::nth(...), 0)`.
By the time `spellings` searches for subterms with `same_key(lhs, t)` (head
`ctrl_byte_at`), `ctrl_byte_at` has been reduced away, so `rewrite` refuses with:

```
error: `rewrite`: the goal `SlotFull(ctrl2, g, lane)` does not mention the equation's left side `ctrl_byte_at(ctrl2, g, lane)`
  note: an occurrence is a subterm with the left side's head that converts to it, as written or one unfolding of it
```

Minimal repro:

```heather
import bitvec;
import list;
fn ctrl_byte_at(ctrl: List<u64>, g, lane: Nat) → u64 { ctrl.nth(g).unwrap_or(0) }
spec fn SlotFull(ctrl: List<u64>, g, lane: Nat) → Type { ctrl_byte_at(ctrl, g, lane) < 0x80 }
theorem slot_full_of_eq(ctrl1, ctrl2: List<u64>, g, lane: Nat,
    eq: ctrl_byte_at(ctrl1, g, lane) = ctrl_byte_at(ctrl2, g, lane),
    f: SlotFull(ctrl1, g, lane)): SlotFull(ctrl2, g, lane)
{ rewrite(sym(eq), f) }
```

The same over-unfolding affects `lib/std/data/swiss_table.hthr` lines 373, 978,
1260, 1594 (`SlotFull`) and line 2258 (`t.has(k) = True`, where `t.has` unfolds
to `swiss_has(...).eq_bit(1)` but full `whnf` unfolds `eq_bit` and `swiss_has`).
When the transported proof's own type is not wrapped (`h2_lt: h2 < 0x80`),
`rewrite(sym(cb), in := h2_lt)` works around it; when both source and goal are
wrapped (`slot_full_of_eq`, line 373), neither direction succeeds.

What a fix needs: an intermediate single-δ-step head unfolding rung in
`rewrite_motive` (unfolding the head definition of `goal` or an `Id` side one
step without reducing its arguments' heads) before falling back to full `whnf`
`matching::expose`. Related: [[rewrite-by-ih-after-unfolding]].

## Log

- 2026-12-08: Filed while auditing `JRewrite` misses on `lib/std/data/swiss_table.hthr`.
- 2026-12-08: Fixed by adding `Rewrites::unfold_goal_steps` (`Unfold::Proposition`, up to 8 head steps on `Type::El` and `Type::Id` sides) between the goal-as-written check and `matching::expose` in `crates/elab/src/rewrite.rs`.
