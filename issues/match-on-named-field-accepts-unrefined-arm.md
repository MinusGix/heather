---
title: match x.f, with the goal reaching x.f through a definition: elaborator accepts an arm the kernel refuses
status: closed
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

## Log

- 2026-12-01: The missing refinement is fixed for the shape found. `match x.neg { … }` against `x.signed() = … ∨ x.signed() = …` left the goal unrefined because the motive's last rung (`matching::expose_below`, goal-motive-synthesis-design §4.5) read the reduced goal below `Π` and `Σ` formers but not into a sum, and a `∨` reduces to a sum of its constructors' payloads. It now reads both sides of a `Sum`. A plain equation goal was already refined (the third rung). lib/_tests/lang/match_field_disjunction_tests.hthr: the two-way and nested three-way disjunctions check, and the swapped arms are refused. On "the elaborator accepted `refl`": that is by design, not a second defect. The elaborator checks `refl` only as far as it must and leaves convertibility to the kernel's final check (the contract at `Elaborator::elab_check`), so the refusal reached the user as a kernel diagnostic naming both sides. What stays open: the local-scrutinee exception in `Inductives::named_fields` can go only once `field_rewrap` rebuilds a local around a named projection. That is a cleanup with no failing case behind it, so it is noted rather than tracked.
