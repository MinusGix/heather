---
title: bv_decide: read widen_bits and sresize at numeral widths
status: open
labels: [bitvec,solver,tactics,feature]
area: tactics
created: 2026-12-13
updated: 2026-12-13
---

`bv_decide` does not read `BitVec::widen_bits` or `sresize` (FunctionIR's `Resize`/`SignResize`), nor a word folded over a list of bytes by a recursive function. Code generated from another model (vendor/sequent-isa/x86isa.hthr) spells every width change these ways, so each value fact about it needs a bridge first. The bridge is a `refl` restatement in words the reader knows: `truncate`, `zero_extend`, `sign_extend`, and the byte fold written out (`sq_le4`/`sq_le8` in scripts/hol-import/heather/x86_sim_decode.hthr).

At numeral widths, read `widen_bits(w, n, x, s)` as follows:
- the low `w` bits of `x` (`BFrom`) when `w <= n`;
- `x` padded by `s` when `w > n`: zeros for `False`, and `BSext` when `s` is `x.sign_bit()`, which is `sresize`.

The library already proves the wide case (`BitVec::widen_bits_concat`, `sresize_sign_extend`).

When the tactic reads such a call whole, its counterexample message reports a value that holds only of the opaque atom. For example, `sq_imm8(v) = v.sign_extend(56)` "fails at v = 128". The message does say "if those values are possible together", but it still reads like a false claim.
