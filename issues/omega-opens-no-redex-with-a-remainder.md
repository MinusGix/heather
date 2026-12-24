---
title: omega doesn't compute a call or a pair whose result is a %, /, - or max
status: open
labels: [omega,tactics,proofs]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

`omega` computes a call of a `λ`, a `let` and a part of a pair, but only if the result is a sum or an unknown. If it is a `%`, `/`, `-` or
`max`, the whole call stays one unknown:

```heather
import std::core; import std::num; import std::num::facts;

theorem sum(a, c: ℕ, h: (|r: ℕ| r + 3)(a) <= c): a <= c { by omega }                    // checks
theorem sub(a, c: ℕ, h: a - 3 <= c): (|r: ℕ| r - 3)(a) <= c { by omega }
theorem mod(a, b, c: ℕ, h: a % b <= c): ({ let r = b; (r, a % r) }).snd <= c { by omega }
theorem most(c, n: ℕ, h: (|c: ℕ| max(c, 3))(c) <= n): c <= n { by omega }
```

    error: omega: counterexample to (|n: Nat| n - 3)(a) <= c [(|n: Nat| n - 3)(a) = 1, c = 0, a = 3]

The counterexample is false. Without the `λ`, `let` and pair all of them check.

Such goals come out of every rule about loops: the next state is `({ let r = a % b; (b, r) }).snd`, and an invariant is a `λ` that is
applied to it. In `lib/std/cost/euclid.hthr` the proof of a round writes its two goals out again for that reason. In `growth.hthr` a bound holds from
`max(self.start, next.start)` on, which is the case of `most`.

## Done when

All four check. A term that `omega` takes as an unknown has no call of a `λ`, no `let` and no part of a pair at its head.
