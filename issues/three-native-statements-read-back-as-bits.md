---
title: Three statements of lib/native are shown with another type than they have
status: closed
labels: [elaborator, tests, regression]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
milestone: [nc-optimizer]
---

`native_reads_back` in `crates/k1-modules/tests/read_back.rs` fails on `claude/next` at 4cea6bd63. It prints every statement and reads the text again, and three of them come back with `Bits(64)` where
they have `BitVec(64)`:

| Statement | In `claude/next` since |
|---|---|
| `Spread::filled_or` in `lib/native/machine/lanes/bits.hthr` | 6d49baa4f or before, with the lanes (640f3fb1b) |
| `Bytes::near_sub` in `lib/native/machine/hand_lines.hthr` | after 047d8089a (28b7b0407) |
| `multiple_right` in `lib/native/machine/multiply.hthr` | after 047d8089a (ed86c9a2d) |

They have one thing in common. The left side is a call of `BitVec::sub` or `BitVec::bor`, which gives a `BitVec(64)`, and `x` is a `Bits(64)`. It is printed with the sign, and `x - y` takes its type from `x`:

```heather
theorem near_sub(x, y: Bits(64), …): BitVec::sub(x, y) = signed_far(Bits::zext(32, BitVec::sub(x, y)))     // an equation in BitVec(64)
theorem near_sub(x, y: Bits(64), …): x - y = signed_far(Bits::zext(32, x - y))                             // one in Bits(64)
```

**What mends it:** the sign in the three statements, `x - y`, `… | …` and `x + Act::scaled(x, s) + signed_far(0) = x * multiple(s)`. Tried at 4cea6bd63: all of `lib/native` builds, and the test passes. It isn't done here, since the
files belong to the sessions that work on the compiler.

`Bits(64)` and `BitVec(64)` are the same type, so no proof is wrong. [[type-names-in-finished-calls]] is another case of two names for one type.

## Log

- 2026-12-24: Mended: near_sub and multiple_right by the machine code session, filled_or in b2a6e182c. native_reads_back passes.
