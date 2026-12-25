---
title: A routine whose plan for the registers fails gets slow code, and nobody is told
status: open
labels: [native,diagnostics]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

If the plan for the registers doesn't pass its test, `finish_with` takes code in which every word has a slot of its own.
The program is right, and slow. Nobody hears of it: `heather build` says nothing, and `heather build --report` neither.

*Example:* until 2026-12-25 a call with sixteen or more different constants had no plan that passed. `line_has` with the
tables of `x.*theorem` was such a call. It showed only because the proof about it took 92 of the 100 million steps that
one may take, and the build tried thirty other choices of routines first. With a plan it takes 36 million
(`lib/native/examples/many_arguments.hthr`).

**What would help:** `heather build --report` says it for each routine that has no plan, as a mistake of the compiler:
"no plan for the registers passed, so each word is in memory. Please report it." And a test that builds the programs of
`bench` and `examples` looks for this line. `Finished` knows it: `finish_with` in `lib/native/machine/routine.hthr` tests
`done.ok`, but doesn't keep the answer.

**How to see a plan today:** ask for `choose_plan(conv, part, picked).moves` in the question that `report` in
`crates/k1-cli/src/build/native.rs` writes, and show the copies as text.
