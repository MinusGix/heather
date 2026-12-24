---
title: `fn U::down` outside of `namespace U` can not call itself
status: open
labels: [names,elaborator]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
struct U { n: Nat }
fn U::down(n: Nat) → Nat { match n { Zero => 0, Succ(k) => U::down(k) } }    // error: unknown name `U::down`
```

With `namespace U { fn down(…) { … down(k) … } }` it checks. In both cases the function is called `U::down`, so the reason isn't visible.

## Done when

It checks, or the message says to put it in `namespace U`.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].
