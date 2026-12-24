---
title: A file that nobody closes, and a Result that nobody looks at
status: open
labels: [design, language, ownership, ask-minus]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-sequencing]
---

Minus, 2026-12-24, about [the new cat](../docs/library/cat-after.hthr): "How does closing work if we forget to do it? Unsure on right method there." And about errors: "We don't want panics. Result. Println should give result too." The first is question 157 in [questions.md](../docs/questions.md).

**Today nothing notices either.** This checks, and the file stays open until the program ends:

```heather
let mut file := disk.open(name)?;
copy(&mut file, &mut out)
```

And with `e?` it gets easier to forget: the function leaves before the line that closes.

## Two rules

**1. What has to be given back can't be dropped.** An opened file, a block from the heap and a `Result` are values that somebody has to do something with: use, return or hand on. If a way out of the function leaves one behind, that is an error, and it names the way:

```text
print_file: `file` is still open when this returns
  7 |     copy(&mut file, &mut out)?;
                                  ^ here, if the copy fails
  write `defer disk.close(file);` after it was opened, or return it
```

For a `Result` it says that nobody looked whether it worked. Who really doesn't care writes `let _ := out.write(t);`.

**2. `defer` runs a line at every way out.**

```heather
let mut file := disk.open(name)?;
defer disk.close(file);
copy(&mut file, &mut out)
```

It means nothing else than that the line stands before each `return`, each `?` that leaves, and the end. So a theorem about the function sees it, in the order in which it happens.

**Agreed** (Minus, 2026-12-24): "Yeah we should be forced to close. This may need extension, unsure... In some sense this is like abstract tokens that have to be returned to the type but that'd be an overly intricate methodology lol."

No token is needed for it: **the opened file is the token.** `disk.close(file)` takes it, so afterwards nobody has it, and the check only asks at each way out whether somebody still does. Nothing is written in the program for that, and nobody sees a second value. The extension comes with files inside other things: a list of opened files has to be
closed as a whole, and a struct that holds one has to be given back too. That is one rule, "what holds something that must be given back must be given back", and it comes from the types.

## Why not as in Rust, where it closes by itself?

- `Drop` is a call that isn't in the source. A theorem speaks of what a program does to `disk`, and closing changes `disk`, so it should be visible there.
- What goes wrong in `Drop` is lost. A `BufWriter` that is dropped can lose the end of the text without a word.
- **For plain memory it is right:** nobody wants to write `defer` for a list. Memory isn't part of what a function means, so the compiler gives it back by itself.

So the line is: what the outside can see is written, and what it can't see happens by itself.

## What it needs

- The first rule is the used-once condition that [the design of the outside world](../docs/language/outside-world-design.md) wants in §6. It is a check of the elaborator or of ownership, and nothing in the kernel. Which types it is for is said at the type, for example `must_use struct OpenFile`.
- The second is a change of the text, before anything is elaborated. In a loop it runs at the end of the round.
- `defer` holds `file` and `disk` until the end. Between, `file` can still be lent, so the check of loans has to treat the line as if it stood at each end.

## Done when

`print_file` checks as in the sketch, the same without `defer` is refused with the place, `out.write(t);` alone is refused, and a theorem says that `cat` closes each file that it opened.
