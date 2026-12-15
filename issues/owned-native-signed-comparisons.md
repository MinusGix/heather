---
title: "owned + bytes_level: native signed `TLtSigned`/`TLeSigned` (`jl`/`jle`) instead of sign-bit XOR lowering"
status: closed
labels: [ownership,native,perf,x86-64]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-15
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

## Resolution

Implemented true zero-axiom native signed comparisons end-to-end:

- **`body.hthr` / `checker.hthr`:** Added `Test::TLtSigned` and `Test::TLeSigned`
  with `Width::lt_signed` (`BitVec::signed_lt_bit`), `Width::le_signed`
  (`!b.signed_lt_bit(a)`), and `Test::width_ok` (requiring 64-bit operands).
- **`placement.hthr` / `placement_leave.hthr` / `place_complete.hthr` / `spec_auto.hthr`:**
  Added `PEnv::cmp64`, lowering `TLtSigned(a, b)` → `SignedLessThan(64, d, a, b)`
  and `TLeSigned(a, b)` → swapped `SignedLessThan(64, d, b, a)` with zero-axiom
  soundness (`lv_test_lt_signed`, `lv_test_le_signed`) and completeness
  (`pc_cmp64`, `pc_test`) proofs. Reuses the existing zero-axiom x86-64
  `CompareOp::Less` lowering (`cmp` + `jl`/`jge`, branchless `setl`, and
  `cmovl`/`cmovge`).
- **`owned.hthr`:** Updated `reflect_signed_cmp` to emit `TLtSigned`/`TLeSigned`
  directly at 64 bits (zero extra instructions) and `Cast(WBits(64))` (0 insns) +
  `PShl(64 - w)` + `TLtSigned`/`TLeSigned` at narrow widths (`SInt(8|16|32)`).

### `poly_eytz_lb_i64` before vs after

- **Before (sign-bit XOR):** 195 bytes of code, 408 B stack budget, 3 callee-saved
  spills (`r12`/`r13`/`r14`), `movabs rcx, 0x8000000000000000` in preheader and
  `mov` + `mov` + `xor` + `xor` + `cmp` + `setb` in the hot loop.
- **After (native `TLtSigned`):** **135 bytes** of code (**-60 B / -30.8%**),
  **368 B** stack budget, **0 callee-saved spills** — byte-for-byte identical to
  `poly_eytz_lb_u64.s` (135 B) except for a single opcode byte (`0x92` `setb` →
  `0x9c` `setl`):

```asm
mov    r10, QWORD PTR [rdi+r8*8]
cmp    r10, rdx
mov    r10d, 0x0
setl   r10b
lea    r8, [r10+r8*2]
```

Branchless signed select (`a.min(b) + c` on `SInt(64)`) compiles to `cmp rdi, rsi; cmovl rsi, rdi; add rsi, rdx; mov rax, rsi; ret` (14 bytes).
