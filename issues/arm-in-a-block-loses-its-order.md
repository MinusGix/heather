---
title: "omega fails in an arm with braces: `{ by omega }`"
status: open
labels: [elaborator,tactics,match,bug]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

`by omega` proves the goal of an arm. In braces it doesn't:

```heather
import std::core; import std::num; import std::num::facts;

theorem plain(p: Bool, n: ℕ, h: n <= 3): n <= 7 { match p { true => by omega, false => by omega } }       // checks
theorem block(p: Bool, n: ℕ, h: n <= 3): n <= 7 { match p { true => { by omega }, false => by omega } }
```

    error: omega: unsupported goal or hypothesis (expected linear Nat arithmetic)

A hole shows why. In the arm the goal is no longer `n <= 7`:

    goal: #581.fst(n, 7)

The same happens after `let` or `have` in the arm, in the arms of `induct`, and with `<`. `by linarith` fails there too, on ℕ and
on `Int` ("linarith endpoint mismatch, expected match n { … }"), and `by ground` says "can't prove `#581.fst(a, b + 1)`". With `=`, in
a class, and in the branches of an `if`, all is well.

The cause is in `specialized_branch`, `crates/elab-v2-arena/src/nominal.rs:2593 @ 6fe0b6e`:

```rust
// Keep arithmetic heads intact for the tactic's own reducer.
let goal = if matches!(self.ast[matrix.arms[first.arm].kind.body].kind, X::By(_)) { goal }
    else { self.a.whnf(self.module, goal, d)? };
```

An arm that isn't directly `by …` gets its goal in weak head normal form, and that opens `<=`. An arm only needs the motive applied to
its constructor, which is a beta step.

Until then one repeats the goal: `{ have r: n <= 7 := by omega; r }`. It came up while writing the proofs in `lib/std/cost`, where many arms have a few lines
before the `by omega`.

## Done when

`block` checks, also with a `let` before the `by omega`, and `?goal` in an arm prints `n <= 7`.
