---
title: Small buffers on the stack
status: open
labels: [ownership, native, bytes-level, x86, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-04
updated: 2026-12-24
---

Many functions need a small scratch buffer: 20 bytes for the digits of a number, 64
words for SHA-256, a table that is filled at the start. It should lie on the stack, with no
memory to ask for and no extra parameter.

```heather
fn f(a: u64) → List<u64> { replicate(16, a) }
```

`by read` refuses this: "this builds a buffer or word one piece at a time". So today
the caller has to hand in a buffer. Every buffer of a compiled function is a parameter.

## What should happen

- A buffer of a fixed size that a function makes and doesn't return lies in its frame.
- It holds a known value from the start, such as zeros. The function gives the same answer each time.
- Giving it back as a result is refused, because the frame is gone by then. The message says so.
- The size counts for the stack that the function's theorem asks for. The old limit was 4096
  bytes, so that no page is skipped.
- A second need: `t[0]` after `let mut t = replicate(16, 0); t[0] := a; t[1] := b;` must be
  known to be in range. Today `omega` gives up on it, since it doesn't know the length after two writes.

[The design for ownership](../docs/language/ownership-k1-design.md) says how the check sees such a
buffer (§7): an area that the function owns and may not give away.

## Done when

The function that writes a number in decimal compiles without a buffer parameter for its digits.

The old toolchain had `List::on_stack(v, N)`, at the start of a function only:
`git show legacy-final-2026-12:issues/owned-div-rem-and-stack-arrays.md`. Unsigned division works today
(`lib/native/examples/division.hthr`), and signed division belongs to [[x86-idiv-signed-division]].
