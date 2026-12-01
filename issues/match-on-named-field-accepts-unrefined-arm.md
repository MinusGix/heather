---
title: match x.f, with the goal reaching x.f through a definition: elaborator accepts an arm the kernel refuses
status: open
labels: [elaboration,defect,records]
area: language
created: 2026-12-01
updated: 2026-12-01
---

The elaborator accepts an arm that the kernel then refuses, when a `match`'s
scrutinee is a record field that the goal reaches only through a
definition's body. Found while landing [[nested-exists-match-cost]].

```heather
import logic; import nat; import int;
record Fin3 { neg: Bool, mag: Nat, ok: mag < 5 }
fn Fin3::signed(self x: Fin3) → Int { match x.neg { False => x.mag.int(), True => -x.mag.int() } }
// the kernel rejected `Fin3::sc2`: NotConvertible. `refl` needs both sides
// to be definitionally equal, but `signed(x)` and `int(x.mag)` are not
theorem Fin3::sc2(x: Fin3): x.signed() = x.mag.int() ∨ x.signed() = -x.mag.int() {
    match x.neg { False => Inl(refl), True => Inr(refl) }
}
```

The goal as the arm sees it (`?g` in place of `refl`) is unrefined,
`signed(x) = int(x.mag)`: the motive did not abstract `x.neg`, which occurs
only inside `signed`'s body, so the emitted match has a constant motive.
But the elaborator's own check of `refl` at that goal succeeds, so some
reading of the scrutinee (the arm's case-split equation) reaches the
elaborator's conversion and not the term. Two defects, then: the accepted
arm (a kernel refusal behind an accepted arm should not happen), and the
missing refinement (`match x { Fin3(n, m, ok) => match n { … } }` does
refine, by rebuilding `x` around the walk projection in
`matching::field_rewrap`, which reads `fst(sndʲ x)` and not a named
projection `Fin3#projⱼ(x)`).

Done when `sc2` either checks (the goal refined through `signed`'s body,
or `x` rebuilt around a named projection the way `field_rewrap` rebuilds it
around the walk) or is refused by the elaborator with the goal it could not
close, and a test pins it. Once `field_rewrap` reads named projections, the
local-scrutinee exception in `Inductives::named_fields` can go.
