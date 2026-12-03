---
title: owned fn: a write of a &mut sequence under an if, then a use of it, is refused
status: closed
labels: [ownership,reflector]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`owned`'s reflector refuses a function where an `if` writes a `&mut`
sequence in one arm and the sequence is used after the `if`:

    owned fn ja(buf: &mut List<u8>, at: u64) → u8 {
        if buf.nth(at.toNat()).unwrap_or(0) = 9 { buf[at.toNat()] := 32; }
        buf.nth(at.toNat()).unwrap_or(0)
    }

fails with "ownership / aliasing check failed: `buf` is used after it was
moved". With no later use (kernels.hthr's `untab`) it is accepted. The
work-round is one unconditional write of a selected word:
`buf[i] := if b = 9 { 32 } else { b }` (filters.hthr's `untab`). The
join's two arms presumably answer the sequence differently (one a write's
result, one the parameter, read whole).

Wanted: the `if`'s join carries the sequence as the written parameter in
both arms, so a conditional write followed by a use is accepted.

## Log

- 2026-12-03: -
