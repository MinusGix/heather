---
title: Let a type name in a finished call still become plainer
status: open
labels: [elaborator]
area: elaborator
created: 2026-12-22
updated: 2026-12-23
---

When two names of a type meet in a hidden argument, the plainer one is kept
(`crates/elab-v2-arena/src/plainer.rs`). That needs the hole that the argument
came from. The type of a finished constructor call is returned with its holes
replaced (`nominal.rs`, where it returns `self.a.zonk(goal)`), so the rule can't
reach the arguments of that call any more.

In `Access::linearAddress(…) == Prog::ret((v, q))` the left side says
`Pair<Bits(64), Regs>`. `Prog::ret` gets that type, but `Pair::mk` keeps `Linear`,
which is what `v` is called.

One statement in `lib/x86` is affected (`Words::some_bytes`). It is among the exceptions in
`crates/k1-modules/tests/read_back.rs`. Returning the type with its holes should
fix them, but keeping holes in more places made some declarations run out of
steps before, so it has to be measured.
