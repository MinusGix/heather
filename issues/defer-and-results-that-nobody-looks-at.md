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

## From the side of a real program

From writing `cat`, `copy` and `grep` with a `write` that returns a `Result` ([the design](../docs/language/outside-world-design.md#16-a-write-says-whether-it-worked), [the prototype](../examples/compiler-sketch/write_errors.hthr)). Both rules are right. Five things to add:

**1. The rule for a `Result` is half built.** `out.write(t);` with the answer thrown away is refused today, for every type and with no mark on it. What still goes through is a name that nobody looks at:

```heather
let answer := out.write(b"Hello, ");
out.write(name)
```

So this doesn't need `must_use` on `Result`. A name that is never used is worth a message whatever it holds. The mark is only needed for what has to be given *back*, such as a file.

**2. `defer` is for what is the same at every way out.** A file that was read is closed the same way, whatever happened. Two other things in real programs aren't like that, and the first rule covers them without `defer`:

- *A draft* is put in its place if all went well, and thrown away otherwise (`copy_to` in [copy.hthr](../examples/world/copy.hthr)). `disk.place(draft, name)` and `disk.discard(draft)` both take it, and the check asks only that one of them does.
- *A buffer* returns two things from `close`: whether all arrived, and the output behind it. The program needs both. If it leaves with `?` while the buffer is open, the end of the text is lost, and `out` with it. So between `Buffered::new(out)` and `close` there is no `?`: the answer gets a name, the buffer is closed, and then one looks at both. Being forced to close finds exactly this mistake. It happens once, in what stands around `main`, and `cat` itself never sees the buffer.

**3. What `defer` throws away should be refused, like in any other line.** Closing a file that was *written* can fail: on a network drive, Linux may tell only then that the disk is full. If such a `close` returns a `Result`, then `defer disk.close(file);` loses the one message that matters. With the same rule as for a line, it is refused, and one writes `defer let _ := disk.close(file);` or closes by hand. For a file that was only read, `close` keeps returning nothing, since no program could do anything with the answer.

**4. The extension comes with the first program that has several files open.** `cat`, `grep` and `wc` have one at a time. `paste a b c` reads from all of them at once, and if `c` isn't there, `a` and `b` have to be closed. It needs `defer for file in files { disk.close(file); }`, a list that has to be given back because its elements have to, and a list that grows while the `defer` for it is already written. I would build the rule for one file first and use `paste` as the test for the rest.

**5. Two things it doesn't find.** A file given back to another disk than its own: a program has one disk, so I would leave that. And a server that opens a file for each request and keeps them all in a list has given nothing up and will still run out. That is a claim about a number, so a theorem has to say it, and `Files` would need to count what is open. Nobody asks for it yet.

**Is it in the way?** In `print_file` it is one line, and it is the line that one forgets. In `cat`, `grep`, `wc` and `main` there is nothing to write.

## What it needs

- The first rule is the used-once condition that [the design of the outside world](../docs/language/outside-world-design.md) wants in §6. It is a check of the elaborator or of ownership, and nothing in the kernel. Which types it is for is said at the type, for example `must_use struct OpenFile`.
- The second is a change of the text, before anything is elaborated. In a loop it runs at the end of the round.
- `defer` holds `file` and `disk` until the end. Between, `file` can still be lent, so the check of loans has to treat the line as if it stood at each end.

## Done when

`print_file` checks as in the sketch, the same without `defer` is refused with the place, `out.write(t);` alone is refused, and a theorem says that `cat` closes each file that it opened.
