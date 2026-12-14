---
title: "owned + bytes_level: native signed `TLtSigned`/`TLeSigned` (`jl`/`jle`) instead of sign-bit XOR lowering"
status: open
labels: [ownership,native,perf,x86-64]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

`lib/lang/ownership/owned.hthr` currently lowers signed `SInt(w)` comparisons
(`<`, `<=`, `lt_bit`, `le_bit`, `min`, `max`) by XORing both operands with the
sign bit `2^(w-1)` and reusing unsigned `TLt`/`TLe`:

```
(a ^ 2^(w-1)) < (b ^ 2^(w-1))
```

This was a clean zero-TCB-cost way to unlock certified signed comparisons
immediately (working through `body.hthr`, `placement.hthr`, `bytes_level`,
`spec_auto`, and `EndToEnd` with zero backend changes). However, in hot loops
like `poly_eytz_lb_i64` (191 B vs 172 B for `poly_eytz_lb_u64`), each signed
comparison emits extra `movabs` + `xor` instructions instead of a single
`cmp` + `jl`/`jle` (or `cmovl`/`cmovle`).

## Wanted

- Add signed word comparison tests (`TLtSigned`/`TLeSigned` or signed flag on
  `Test`) in `body.hthr`, `placement.hthr`, `bytes_level`, `spec_auto`, and the
  x86-64 emitter (`jl`/`jle` with `SpecTotal` / `EndToEnd` soundness proofs).
- Lower `SInt(w)` `<` / `<=` / `lt_bit` / `le_bit` directly to native signed
  comparisons in `owned.hthr`.

## Coordination note

Touches `lib/native/bytes_level/` and x86-64 lowering — coordinate with active
optimizer work so passes don't conflict.

## Related

- `lib/lang/ownership/owned.hthr` (`reflect_signed_cmp`)
- `lib/native/data/poly_data_native.hthr` (`poly_eytz_lb_i64`)
- `crates/linked/generated/poly_eytz_lb_i64.s`
- [[sint-native-lowering]]
