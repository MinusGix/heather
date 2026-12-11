---
title: omega gets stuck on x % 2^64 at width 64 (power or literal divisor)
status: open
labels: [proofs,omega,tactics,bitvec]
area: tactics
created: 2026-12-11
updated: 2026-12-11
---

`omega` cannot do the modular-addition step at width 64, with the divisor
spelled either as a power or as a literal (probed 2026-12-11 with the debug
binary, `-L lib --cache --accept-stale-images`):

```heather
theorem pow_divisor(a, b: Nat, ha: a < Nat::pow(2, 64), hb: b < Nat::pow(2, 64), h: Nat::pow(2, 64) <= a + b):
    (a + b) % Nat::pow(2, 64) + Nat::pow(2, 64) = a + b { omega }
// stuck; CutSat's model reads `2 ^ 64` as an unknown (= 2)

theorem literal_divisor(a, b: Nat, ha: a < 18446744073709551616, hb: b < 18446744073709551616, h: 18446744073709551616 <= a + b):
    (a + b) % 18446744073709551616 + 18446744073709551616 = a + b { omega }
// stuck: "Omega coefficient overflow while multiplying coefficients";
// the model again reads the literal as an unknown (= 2)
```

[[omega-constants-beyond-u64]] made a closed `Nat::pow(2, 64)` reflect as its
value in comparisons, but in divisor position the power stays an atom, and the
`% c` expansion at a literal `c` of `2^64` overflows its coefficient
arithmetic. This is exactly the carry fact a 64-bit word proof needs
(`toNat_add_mod`).

Workaround used in `scripts/hol-import/heather/x86_sim_flags.hthr`
(`sq_flag_cf_add`): rewrite `pow(2, 64)` to the literal by `refl`/`cong_fn`,
and state only the comparisons omega needs, not the modular equation.

Done when both theorems above check, or omega's message says why not.
