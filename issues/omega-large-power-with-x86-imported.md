---
title: `omega` never comes back on `pow(2, 32) + x` when the x86 model is imported
status: open
labels: [tactics,omega,performance]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num;
import std::tactic;
import x86::Base::Bits;

theorem apart(l, x: Nat, h: l < pow(2, 32), e: l = pow(2, 32) + x): Empty { by omega }
```

This doesn't come back. After 60 seconds of processor time there was no answer and no message. Without the last import it checks at once.

How the time grows with the exponent, for the whole command:

| `pow(2, n)` | processor time |
| --- | ---: |
| 12 | 0.44 s |
| 13 | 0.63 s |
| 14 | 0.95 s |
| 15 | stopped after 60 s |
| 32, without `x86::Base::Bits` | 0.31 s |

So the time doubles with the number up to 2^14, and from 2^15 on something else happens. My guess: with the model imported `+` goes through another instance ([[x86-import-changes-number-operators]], [[omega-misses-sums-when-x86-is-imported]]), so the sum is an unknown for `omega`, and a comparison of two unknowns takes the number apart one by one. I haven't looked for the place.

- The same number written out, `4294967296 + x`, is no problem.
- A comparison without the sum, `l < pow(2, 32)`, is no problem.
- It is the same for `fn w → Nat { pow(2, 32) }` and `w() + x`.

It cost me half an hour in `lib/native/machine/frame.hthr`, where a check of the whole file used 600 seconds and said nothing.

*Way around:* a theorem about any number `w`, used with the large one: `theorem below_not(l, p, w: Nat, h: l < w, g: w <= p): l = p → Empty { by omega }`.

## Done when

The theorem above checks as fast with the import as without it.

## Log

- 2026-12-24: A much smaller case, with `import x86::Base::Bits;`: `16 * i + 16 = 16 * Succ(i)` checks, and `32 * i + 32 = 32 * Succ(i)` stops with "exhausted fuel or structural limit" after 0.8 s. Without the import the one with 64 takes 0.01 s. In a proof with more hypotheses the same step took 15 s (`lib/x86/Thread/Programs/Sha256Blocks.hthr`), and a goal that needs only `Succ(i) + k == n` then fails with a counterexample that treats `Succ(i) + k` as an unknown.
