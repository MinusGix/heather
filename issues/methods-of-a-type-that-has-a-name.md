---
title: t.lines() works for a Text, but not for the rest of one
status: open
labels: [language,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`fn Text → Sort { List<u8> }` is a name for a type, and `Text::lines` a function on it. `t.lines()` is found if `t` was declared as a `Text`. In a `match` it isn't:

```heather
fn Word → Sort { List<ℕ> }
fn Word::size(w: Word) → ℕ { len(w) }
fn twice(w: Word) → ℕ { match w { [] => 0, [_, ..rest] => rest.size() } }      // unknown field or method `size` on `List`
```

`rest` is a `List<ℕ>`, since that is what `Cons` takes. The same for `(a ++ b).lines()` and `b"…".lines()`. So `lib/std/world/text.hthr` writes `lines(rest)` inside of `namespace Text`, and `t.lines()` outside.

One way: if a method isn't found on `List<u8>`, look in the names that this file knows for exactly that type. If two of them have it, that is an error which names both.
That is a rule of the language, so it is for Minus to decide.

## Done when

It is decided, and the three forms work or are refused with a message that says `Text::lines(rest)`.
