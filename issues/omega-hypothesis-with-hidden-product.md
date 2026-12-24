---
title: omega runs out of fuel when a hypothesis has a product behind a definition
status: closed
labels: [tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

In `lib/std/data/tree/bit_levels.hthr`, a set with levels has `room()`, which computes to
`64 * len(ws)`. With `h: x < (level(ws, above)).room()` in scope, `omega` answers
"exhausted fuel or structural limit" to every goal, also to those that follow from other
hypotheses, such as the same fact written as `x < 64 * len(ws)`.

It began when `claude/next` got both b8b779c4b (these sets) and b5dc27965 (`*` computes).
The type of `h` is computed until `64 * n` has become 64 sums (`Facts::number` in
`crates/elab-v2-arena/src/tactics/facts.rs`), and the solver runs out of steps with those. To
keep a term whole when `number` itself gets too deep doesn't help. It would have to stop at the
product.

The file avoids it by stating the hypothesis as `λ(h: x < 64 * len(ws)) => …`, so that the
other form is never in scope. `bit_tree.hthr` proves the inequality before the other fact is
there.

Closed by 316999d8e: `omega` reads what reduction makes of `64 * n` as the product again. The
example passes, and the two files are as before.

Done when `h: x < (level(ws, above)).room()` gives `x / 64 < len(ws)` by `omega`, or at least
doesn't keep it from using the other hypotheses.
