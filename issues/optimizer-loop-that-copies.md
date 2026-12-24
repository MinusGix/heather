---
title: Make a loop that copies bytes as fast as the library's copy
status: open
labels: [native,perf,optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

A loop that copies one byte at a time should become the processor's own copy, which is 7 to 55 times as fast:

```heather
for i in n { out[i] := from[i]; }        // today: one load, one store and one jump for each byte
```

The library's `copy` comes first. Minus agreed on 24 December 2026, and wants the loop found too: "We will want to infer it as its too common not to." This issue is about that loop.

## What should happen

One rule for the optimizer, with a theorem that this loop returns the same as `copy`. It asks for what `copy` asks for: the two pieces of memory don't overlap. The same rule with a constant on the right side gives `fill`, for `rep stosb`.

A loop that nearly fits shouldn't lose the speed without a word. The output names it and says what is in the way, as in `copy_bytes: not one copy: out[i] is read again in line 7`.

The compiler's language has the copy now: a `Code::call` of `Given::routine(Given::copy)` (`lib/native/given.hthr`). `lib/native/copies.hthr` shows the call, and the proof that it returns `copy_over(to, from)`.

## Done when

`copy_bytes` in the race keeps its loop in the source, and takes as long as `copy`.
