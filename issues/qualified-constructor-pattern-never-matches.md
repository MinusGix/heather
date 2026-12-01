---
title: A module-qualified constructor pattern silently matches nothing
status: open
labels: [elaborator,patterns,bug]
area: language
created: 2026-12-01
updated: 2026-12-01
---

A constructor pattern written with its module qualifier, `bytes_level::Call(g2, args, rs) => …`,
elaborates without error but matches no value — not even a `Call`. With a fallback arm the match
silently takes the fallback everywhere:

```heather
import bytes_level;
fn probe_o(b: bytes_level::Body) → Nat { match b as λ _ => Nat { bytes_level::Call(g2, args, rs) => 1, _ => 0 } }
theorem probe_4(): probe_o(bytes_level::Call(0, Nil, Nil)) = 1 { refl }   // rejected: probe_o(Call(0, [], [])) is 0
```

Found proving the ownership placement seam (M1.2): `StageCall`'s conclusion was
`match o.code as λ _ => Type { bytes_level::Call(…) => …, _ => False }`, so it asked `False` of every placed
call, and the statement looked fine. The bare `Call(…)` pattern works.

Fix: resolve a qualified constructor in a pattern as the constructor (or refuse it with an error
naming the bare form); never bind it to nothing. A probe pinning the behaviour belongs in the elaborator's
pattern tests.
