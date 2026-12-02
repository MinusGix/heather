---
title: owned fn: reflect && / ! tests and while-break, so scanners need no stop flag
status: closed
labels: [ownership,surface]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-02
---

`owned fn`'s loop and branch tests reflect one word comparison (`<`, `<=`,
`=`, as `body::Test` has). A scanner's natural loop, `while i < n &&
is_ident(text[i]) { i := i + 1 }`, has a conjunction, which the reflector
refuses ("unsupported branch condition"). The customer kernel `ident_end`
(`lib/_tests/lang/ownership/owned_customers_tests.hthr`) is written with a
second local and nested `if`s instead (`end := i; i := n` to stop).

Wanted: reflect `a && b` in a test position as nested `Join`s (the second
test under the first's yes arm, the no arms sharing the exit), and `!c` by
swapping arms; and `break` in a `while` (today a `for` over words refuses
`break`), which the lifted `f#run` can express as a `Ret` from the pass.

## Log

- 2026-12-02: Built. `owned.hthr` reads a branch or loop test as connectives over word
  comparisons (`reflect_branch`): `a && b` tests `b` under `a`'s yes arm,
  `a || b` under its no arm, `!a` swaps the arms, on bits, on the
  propositions a `decide_bit` decides (`P ∧ Q`), or through a `Bool`
  helper's definition (`unfold`), e.g. `if !is_lower(b) { break; }`. An arm
  two paths reach is reflected on each. The parser now decides `(a = b)`
  among `&&`/`||` operands and a relation under `!` (`!(b = 32)`,
  `!((b = 32) || (b = 95))`), which had no meaning before. `break` and
  `continue` are built in a measured `while` and a counted `for` (the
  parser lowers them in tail position; `loops.rs` makes each `\0next` the
  loop's own call and each `\0brk` the state as it stands, lifting the loop
  as `f#run` instead of `Loop::steps`); a lifted loop's `Ret` may answer
  words that are not its parameters (a `break`'s). `return` inside a loop
  stays refused. Probes in
  `lib/_tests/lang/ownership/owned_surface_loops_tests.hthr` (`ident_end`
  with `&&`, `ident_end_brk`, `count_seps`, `first_digit`): checked,
  placed, run and lowered. A join whose arms both leave no longer repeats
  its no arm as its (never-run) rest, which had doubled a program per
  nested test.
