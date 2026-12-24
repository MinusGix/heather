---
title: The kernel refuses a proof about an observation of a corec function
status: closed
labels: [elaborator,kernel,codata]
area: kernel
created: 2026-12-22
updated: 2026-12-24
---

The elaborator accepts this and the kernel refuses it with "K1 rejected declaration" and no reason:

```heather
import std::core;
coinductive Run(S: Sort) { now: S, later: Run(S) }
fn run<S>(b: S → S, s: S) → Run(S) { corec Run s { now => |s: S| s, later => |s: S| b(s) } }
theorem v<S>(b: S → S, P: S → Sort, all: (s: S) → P(s), s: S): P(run(b, s).now) { all(run(b, s).now) }
```

It should check: the type and the proof's type are the same expression. Also refused:
`look(n, run(b, s)) == look(n, run(b, s))` by `Refl()`, where `look` recurses on `n` through `later`.

Accepted: the same statement about a variable `r: Run(S)` in place of `run(b, s)`, the statement `P(run(b, s))`
without `.now`, and the proof `let r = run(b, s); …`. Naming the run in a function of its own also works, as `serving` does in
[the sketch](../examples/compiler-sketch/world.hthr).

Not yet known: whether the elaborator builds a wrong term or the kernel is missing a comparison. Nothing false
is accepted either way.

## Log

- 2026-12-24: Closed: done. Both programs of the issue check. Run on 2026-12-24 with the checker of 469b9d7ac: the example of the issue, and look(n, run(b, s)) = look(n, run(b, s)) by Refl(). Coinductive types are in crates/k1/src/nominal.rs
