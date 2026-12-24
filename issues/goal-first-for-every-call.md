---
title: Whether a call may start from its goal depends on where the theorem is
status: closed
labels: [elaborator,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`h` proves `x = y`, and `back` needs `y = x`. A bare `h` is enough if the goal says which way round it has to be:

```heather
theorem back(a, b: Nat, h: a = b): b <= a { by omega }

theorem one(x, y: Nat, h: x = y): x <= y { back(_, _, h) }
```

This checks. If `back` is in another file and imported, it doesn't: "expected `x <= y`, found `y <= x`". The same call also fails if `back` is a hypothesis or a function.

The first try reads arguments from left to right, so `h` decides what the two `_` are. The second try (`retry_forward` in `crates/elab-v2-arena/src/lib.rs`) starts from the goal, but only in calls of something with a
list of its parameters (`Module::modes`). A theorem in the same file has one. An import has none if all its parameters are explicit (`form_of` in `crates/k1-modules/src/lib.rs`), and neither has a hypothesis or a function
like that. Those go through `Elab::positional`, which doesn't look at the goal.

For the same reason the goals that `apply` leaves have no names after an import. With `apart_no` from another file, `?left := …;` says "`apart_no` leaves no goal `?left`. It leaves `?_` and `?_`". The comment on
`Form::params` says that a theorem always has its names, and `form_of` leaves them out.

## What was tried on 2026-12-24

**The goal first in every call.** It breaks calls that prove an equation, because their result can be turned round, too. With `h: same(x, y) = true` and the goal `y = x`, `same_sound(_, _, h)` takes `y` for its first `_`,
and then `h` doesn't fit. From left to right it proves `x = y`, which is then turned. Six proofs in four files broke, and more behind them.

**For an equation, one order or the other by the shape of the theorem** (the goal first for `trans` and `cong`, whose arguments are equations themselves). Three proofs broke, each for another reason.

**For an equation, both ways, one after the other, in each call.** If the goal has holes, the arguments go first, and starting from the goal may not leave a comparison open while there is another chance later. Three proofs of
the whole library break: `Poly2::times_times_x`, `Numbers::clear_is` and `Native::Optimize::one_more_comes`. The patch wasn't kept. It should also pass on errors that ask to
begin again (`Error::wants_more`), and nested calls can double the work at each level, which has to be measured.

## What to do

Better than any of these is probably to decide in each call, and not for the whole declaration: read the arguments from left to right, and if the result doesn't fit the goal, read just this call again from the goal. Then one call in
a proof can need one order and the next call the other, and nothing else is elaborated twice. The second try of the whole declaration would only be for what leaves a hole.

The names of the parameters of imports are a small change by themselves (`form_of`), but as long as they also decide the order, that change breaks `same_sound(_, _, h)` in three places.

## Done when

`one` checks with `back` in the same file, imported, as a hypothesis and as a function. `?left := …` works after `apply` with an imported theorem.

## What was done

What is proposed above (2026-12-24). A call is read from left to right. If its result or one of its arguments then doesn't fit, it is read once more from the goal, just this call (`led_by_goal` in `crates/elab-v2-arena/src/lib.rs`). This holds for every
kind of call. If the goal has holes itself and somebody comes back once they are filled, it waits for that. No proof in the library had to change, and a check of all of `lib/` takes as long as before. A wrong proof of 16 calls inside
each other takes as long, too, since only a call whose own parts don't fit is read twice.

So imports have the names of their parameters now, and `?left := …` works after `apply` with an imported theorem.
