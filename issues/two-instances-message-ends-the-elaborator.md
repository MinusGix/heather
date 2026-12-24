---
title: The message that two instances fit can end the elaborator
status: open
labels: [elaborator,diagnostics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

"Two instances fit here" can be about a term that the search has dropped again. Then printing it ends the elaborator:

> index out of bounds: the len is …, at crates/elab-v2-arena/src/solve.rs, `about`

`instance_from` in `crates/elab-v2-arena/src/instance.rs` keeps `class`, the type for which both instances were found, and a rollback in between can remove it from the arena. I met it with `K: CommRing` where a theorem asks for `K: Semiring` and a vector is a hole. I have
no small example: each time the statement got shorter, the term was still there.

A repair, tried in a scratch build: `Arena::holds(x)` says whether `x` is still in the arena, and the message takes the type that was asked for if `class` isn't.

```rust
let class = if self.a.holds(class) { class } else { ty };
```
