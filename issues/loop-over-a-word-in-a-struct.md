---
title: A loop that counts down a word in a struct isn't seen to end
status: open
labels: [omega,ergonomics,diagnostics]
area: language
milestone: [lang-sequencing]
created: 2026-12-24
updated: 2026-12-24
---

A loop that counts down a field of a struct is refused if the field is a word:

```heather
import std::word;

struct P { x: u64 }
fn down(p: P) → u64 { let mut q := p; while 0 < q.x { q.x := q.x - 1; } q.x }
```

    error: nothing shows that this loop ends: counterexample to P::mk(q.x - 1).x.toNat() - … < q.x.toNat() - … [P::mk(q.x - 1).x.toNat() = 1, q.x.toNat() = 1]. Write `decreasing n` after the condition, …

`omega` takes `P::mk(q.x - 1).x` for a number of its own, though it is `q.x - 1`. With `decreases q.x.toNat()` it is the same. With `x: ℕ` the loop is accepted, and so is a theorem
that says the same outside of a loop: `(P::mk(v)).x.toNat() < 5` from `v < 5`.

The message says `decreasing`, and the guides say `decreases`. A loop takes both, a function only the second. One word is enough.

What helps today is a theorem for each struct, which one shouldn't have to write:

```heather
theorem P::x_is(v: u64): (P::mk(v)).x.toNat() = v.toNat() { Refl() }
register omega P::x_is;
```

Seen in a union-find for machine code, where the state of the walk to the root is a node together with the proof that it isn't larger than the first one.

## Done when

`down` checks as written, and there is one word for what goes down.
