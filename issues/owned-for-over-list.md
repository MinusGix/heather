---
title: owned fn: reflect a for over a list (the foldl step), not only while and counted for
status: closed
labels: [ownership,surface]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-02
---

`owned fn` (`lib/lang/ownership/owned.hthr`) reflects `while` and counted
`for i in lo..hi` loops (lifted as `f#run`, or `Loop::steps` over words),
but not a `for x in xs` over a list: that lowers to `xs.foldl(λ s x =>
f#step(c̄, s, x), v)` (`crates/elab/src/loops.rs`, §5.2), a fold the
reflector has no node for, so it fails with "unsupported expression form".

Wanted: read `foldl` over a list the function reads as a loop function of
the program, as for `f#run`: its state the step's state, an index word
added, the element read at the index (`Read(xs[i])`), its test `i < len`.
The ownership side is unchanged (the list is read-lent to the loop).

## Log

- 2026-12-02: Built. `xs.foldl(λ s x => f#step(c̄, s, x), init)` (and, where the body
  exits, `xs.for_in(…).state(init)`) reflects as a loop function of the
  program (`reflect_fold`): parameters the step's captures, the list (read),
  the state (words, buffers `&mut`) and an index word; its body is
  `Len(xs)`, `Join(i < len, Read(xs[i]) bound as the step's element, then
  the step's own body with each leaf going round with i + 1 (`RFold`), the
  state answered)`. A `break` answers the state; a `return` is refused by
  name. A second read of the state (`.k`, then `.other`) reuses the call
  (keyed by the step, its captures, the list and the start). Probes:
  `sum64` over `List<u64>`, `count_spaces` (two locals) and `lower_prefix`
  (`break`) over `List<u8>` in `owned_surface_loops_tests.hthr`, each
  checked, placed, run and lowered.
