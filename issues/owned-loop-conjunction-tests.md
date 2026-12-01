---
title: owned fn: reflect && / ! tests and while-break, so scanners need no stop flag
status: open
labels: [ownership,surface]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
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
