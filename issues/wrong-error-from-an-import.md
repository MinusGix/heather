---
title: An unfinished proof is hidden by an error in a file it imports
status: open
labels: [diagnostics,modules,linarith]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

When a file has a real error, `heather check` starts over with all imports, and
then elaborates some declarations of the imports from their source again. If one
of those fails the second time, its error is printed and the user's own is lost.

At commit e417f42cc's `lib/std/analysis/functions/log.hthr`, which checks on its own
and as an import of a correct file, this file

```heather
import std::analysis::functions::log;
theorem two: 1 + 1 = 2 { ?a }
```

gives an error in `log.hthr` in place of the goal:

```text
lib/std/analysis/functions/log.hthr:141:66: error: linarith failed: …
  log(1, K.zero_lt_one) < log(x, …)
  log(1, OrderedRing::one_pos) <= 0
```

The theorem is about `log(1)`, where `0 < 1` is a default argument found by
`positivity`. The first time `positivity` finds `K.zero_lt_one`, the second time
the registered `OrderedRing::one_pos`, and `linarith` takes the two spellings of
`log(1)` for two unknowns ([[linarith-inverse-proofs]]).

A second example: `Rat::whole_part_le` in `lib/std/num/rat/round.hthr` names one argument,
`whole_part_bound(i = inv_succ(d), …)`. Without the name the file checks on its own, but any
file with an error that imports `std::analysis::functions::approx` then gets
`round.hthr:55:1: error: type mismatch` in place of its own error
([[instance-chosen-before-its-type]] has the cause). Every time, and not with
all importers: a file with an error that imports only `std::num::rat::round` is fine.

There are two wishes:

- What was accepted as an import should not be able to fail, or its error should
  never win over one in the file that is being checked.
- `positivity` should find the same proof both times.

The library now gives `log::one` the proof as an argument, so the example needs
the older commit.
