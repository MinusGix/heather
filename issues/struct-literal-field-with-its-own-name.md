---
title: `P { a, b }` for `P { a: a, b: b }`
status: open
labels: [syntax,ergonomics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
struct P { a: Nat, b: Nat }
fn mk(a, b: Nat) → P { P { a, b } }      // error: expected ; or }, found `{`
```

After a field with a colon the short form works already, `P { b: 0, a }`. Only as the first field it isn't seen as a structure's value.

As in Rust. `lib/std/world` has `File { raw: raw }`, `Beside { clock: clock, out: out }`, `Logged { log: log, out: out, order: [] }` and more of that kind.

A choice that is Minus's: it is a second way to write a thing, and a short one. *Recommended:* yes, and `fmt` writes the short form.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].
