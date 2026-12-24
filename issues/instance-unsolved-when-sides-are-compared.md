---
title: An operator's instance is still open when an equation is compared, so the check unfolds everything
status: closed
labels: [elaborator,classes,performance]
area: language
created: 2026-12-22
updated: 2026-12-24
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

## Log

- 2026-12-24: The same with a loop: Loop::each_in_lanes(8, some, xs, 0, fits) for a sum of u64 ran out of steps, and one for u32 took 6.2 million. Only the left side says what op is, and the right side has laws.unit, which is known once the instance of op is found. Now each side is compared alone first if an instance is still open, and what it tells is used for the other side. Both take 15 thousand steps. The example with called_returns checks too.
