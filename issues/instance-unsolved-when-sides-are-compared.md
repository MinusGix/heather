---
title: An operator's instance is still open when an equation is compared, so the check unfolds everything
status: open
labels: [elaborator,classes,performance]
area: language
created: 2026-12-22
updated: 2026-12-22
---

`View::called_returns(v, back, to): View::returnTo(View::called(v, back, to)) == back`
(`lib/x86/Thread/Calls.hthr`) can't be used at an address that is written out with `+`:

    theorem c(v: View, base, to: Linear): View::returnTo(View::called(v, base + bv(5, 64), to)) == base + bv(5, 64) {
        View::called_returns(v, base + bv(5, 64), to)
    }

    error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps

The two sides are written the same. A hole shows the difference: the goal has a solved instance
for `+`, and the lemma's type still has a metavariable there. The comparison doesn't solve it first. It
unfolds both sides and runs a load of eight stored bytes on unknown values.

It checks if the sum has a name first:

    let back: Linear = base + bv(5, 64);
    View::called_returns(v, back, to)

`lib/x86/Thread/Programs/Call.hthr` does that. Solving open instances before unfolding would fix it.
