---
title: A text of 4000 bytes is too long for the checker
status: open
labels: [k1]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn text → List<u8> { b"aaaa…" }     // 4000 bytes
```

> elaboration exceeded its limit (depth). Split the declaration into smaller steps

3000 bytes are fine and 4000 aren't. The list is a term as deep as it is long. A program that prints its help text can have one of this size, and the message doesn't say that the text is what is too long.

**Done when** a text of 100,000 bytes checks, or the message points to it and says how long it may be.
