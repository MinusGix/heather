---
title: owned fn: reflect a for over a list (the foldl step), not only while and counted for
status: open
labels: [ownership,surface]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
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
