---
title: "wlog: prove a symmetric claim for one order only"
status: open
labels: [proofs, ergonomics, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

"Without loss of generality `a <= b`." A claim that stays the same when `a` and `b` change places needs a proof for one order only. The old
library had `by wlog(m, n, swap, ordered)`, and two more: `wlog_sign` for `0 <= x` or `0 <= -x`, and `wlog_within` for reals,
where the order can only be decided up to an error. It used them 16 times in 3 files.

Today both cases are written out. This checks:

```heather
theorem t(a, b: Nat, P: Nat → Nat → Sort, sw: ∀ x, y: Nat, P(x, y) → P(y, x), le: ∀ x, y: Nat, x <= y → P(x, y)): P(a, b) {
    if h: a <= b { le(a, b, h) } else { sw(b, a, le(b, a, by omega)) }
}
```

What is noise in a real proof is `P`: the claim has to be stated again as a function of `a` and `b`, with the hypotheses about them inside.
The tactic took `P` from the goal, took along the hypotheses that mention `a` or `b`, and left two goals: the swap, and the claim with `a <= b`.

If the goal is linear, `omega` and `linarith` need none of this. So this is for long proofs, and few of them.

The proved part is in `lib/std/tactic/core/wlog.hthr` (`tactic_wlog_le`, `tactic_wlog_nonneg`, `wlog_near`), and nothing uses it. It needs a tactic that can
move hypotheses into the goal ([[host-elaboration-interface]]). Old tests: `git grep -l wlog legacy-final-2026-12 -- lib/_tests`.
