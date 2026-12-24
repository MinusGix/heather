---
title: A tactic's split of an arm's hidden __match_eq is accepted by the host, refused by the kernel
status: closed
labels: [elaboration,tactics,motives,bug]
area: language
created: 2026-12-07
updated: 2026-12-24
---

Found while dogfooding `cs_grind` on `swiss_table::swiss_update_valid`
(the first-order tactic round, `lib/std/tactic/solver_push_inv.hthr`). A
`by cs_grind()` in an arm of `match Nat::eq_dec(…)` is accepted by the
elaborator, and the kernel refuses the declaration:

```heather
import logic;
import nat;
import omega;
import list;
import owned;
import bitvec;
import swiss_swar;
import swiss_table;
import tactics;

axiom stub<A>(): A;

theorem inr3(ctrl: List<u64>, slots: List<SwissEntry>, key, val: u64, g0, l0, idx: Nat,
    hk0: HasKeyAt(ctrl, slots, g0, l0, key),
    k0: slot_at(slots.put(8 * g0 + l0, SwissEntry(key, val)), 8 * g0 + l0).key = key):
    slot_at(slots.put(8 * g0 + l0, SwissEntry(key, val)), idx).key = slot_at(slots, idx).key
{
    match Nat::eq_dec(idx, 8 * g0 + l0) {
        Inl(eq) => stub(),
        Inr(ne) => by cs_grind(),
    }
}
// error: the kernel rejected `inr3`: NotConvertible. no checking site
// recorded this refusal: the kernel refused `refl`, which has type
// `same(idx, 8 * g0 + l0) = same(idx, 8 * g0 + l0)`, where
// `same(idx, 8 * g0 + l0) = z` is expected
```

What the tactic did (`HEATHER_SAY_TRACE`): pre-inversion split the arm's
hidden `__match_eq: same(idx, 8 * g0 + l0) = z` (`invert match in
__match_eq`), reverting it and re-applying it after the split
(`pre_invert_and_push`'s `app_locals(Hd(h), rev_refs(…))`). The host reads
the arm's `z` as convertible with `same(idx, 8 * g0 + l0)` (it builds or
accepts `refl` there), the kernel does not: the two disagree about what `z`
is inside the arm. On origin/master the same arm runs out of budget before
any proof is returned, so this needed the first-order round's `cs_grind` to
surface; the term it emits is built by the long-standing split/revert path,
not by the new code.

Expected: either the host refuses the `refl` (so the tactic backtracks and
the elaborator reports at the `by`), or `z` is what the host thinks it is
in the term the kernel checks. Workaround in `swiss_update_valid`: the
`Inr` arm keeps its manual `slot_at_put_other` proof.

## Log

- 2026-12-24: Closed: this can't come up any more. The step that split a hidden equation of a `match` is gone. crates/elab-v2-arena/src/tactics/ground.rs and grind.rs have no step that reverts a hidden equation. The need for the equation is in match-arm-equation-k1
