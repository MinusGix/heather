---
title: An output with a page, so that programs can write texts that are computed
status: open
labels: [k1,native,library]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-24
updated: 2026-12-25
---

```heather
errors.write(f"cat: {name}: {why}\n")?;
```

A compiled program can't do this. The text is `b"cat: " ++ name ++ b": " ++ …`, a new list, and code has no place for one. Nor can it have `Buffered`, which joins what waits with what comes (`waiting ++ t`).

**The idea:** a buffer for which it makes no difference how a text is cut. Then `write(a ++ b)` is `write(a)` and then `write(b)`, by an equation, and nobody has to join anything.

**`Buffered` is like that since 24 December 2026.** It always sends full pages. *Example,* with a page of 4 bytes: `write(b"abc")` and `write(b"de")` send `abcd`, and `e` waits. So does `write(b"abcde")`. Before, it sent what waited when the next text didn't fit, so the calls depended on how the program cuts its texts. [`write.hthr`](../lib/std/world/write.hthr) proves:

```heather
theorem Buffered::write_append<W: Write>(b: Buffered<W>, s, t: Text): write(b, s ++ t) = write((write(b, s)).snd, t)
```

- The state is equal and so are the calls, one by one. So this can be a `rule theorem` that the reader uses, and it says nothing about Linux.
- `write(t)` for a text that is there copies it into the page. If nothing waits and `t` has whole pages, those can go out from where they are. So `cat` copies nothing for a large file, as today.
- `f"…"` is a row of `++`, and each part is a text that is there or a number. Numbers need code for `decimal`, which is a loop that writes digits from the back of the page, or digit by digit as in `lib/std/memory/examples/primes.hthr`.

**Errors have to be seen at once,** so for `errors` each `write` ends with sending what waits. *Example:* one call for `cat: roses: no such file\n`, where five short writes would be five calls. The law holds inside of one `write`, which is what `f"…"` needs.

**What it takes**

1. ~~`Buffered` sends full pages, and the equation.~~ Done, and no program's proof changed.
2. ~~A page that code can have, with the same equation.~~ Done: [`Paged`](../lib/std/world/paged.hthr) is a page and how many bytes of it are used. `Paged::same` says that it is `Buffered`, call by call, so whatever is proved for that holds here. The compiler reads it, a byte at a time.
3. ~~The equation for `f"…"`.~~ Done, with any number of parts, constants, errors and numbers: an equation can be about a text that has no place. The errors have it without a page: [`InBytes`](../lib/std/world/in_bytes.hthr) gives each byte to Linux by itself.
4. A second page for a program: `Native::Room` has one, and an input or a disk takes it.

`examples/world/cat.hthr` and `hgrep.hthr` compile as they stand (2026-12-25).

**What a page is worth:** `last_first` of the memory session prints two million numbers in 42 seconds, and 38 of them are Linux's, since each number and each newline is a call. `hgrep` makes 6,400 calls for 3 MB. So each program with an `Output` should get one, and not only those that ask.

**Where the page can lie,** looked at on 2026-12-25:

| | For | Against |
| --- | --- | --- |
| a second room at the start (`Native::Room`) | no call of Linux, nothing can fail, and `Paged` works as it is | a third area beside the room and the stack, in about twelve functions of `machine/main.hthr`. And a seventh word for the arguments, where six come in registers: the address of the stack comes twice today (`from`, and the buffer) |
| a part of the memory from Linux | the same memory for the page of a line that is too long | words of 64 bits today, no bytes, and no `write` from there. Linux can refuse |
| one room, cut in two | the start stays as it is | two parts of a buffer have one version, so a change to one makes the other old |

*Recommended:* the first. It is what `main` of every program needs, whatever happens to the heap.

**The second room is there** (2026-12-25): `Native::Room::behind`, proved from the first instruction to the end in [main.hthr](../lib/native/machine/main.hthr), and all programs still pass their tests with it. *Left:* `heather build` asks for one, and puts `Paged` in front of the output.

**How the second room goes in,** after reading `machine/main.hthr`, `room.hthr` and `machine/arguments.hthr`:

- `Native::Room` gets `behind`: the bytes of a second room, right behind the first. Only a program that has a first one has a second one, so that there are two new cases (with arguments and without) and not eight. A program with nothing but an output has its page in the first.
- `main` gets three buffers: the page of its input or disk (RDI, RSI), the second room (RDX, RCX) and the stack (R8, R9). C's convention stays as it is.
- *The seventh word goes into the second room.* With arguments, `main` also needs the address of the stack, `from`, since Linux gives the texts by address. The start code stores RSP in the first 8 bytes of the second room, and the page begins behind them. In Heather that is `Arguments::word(behind, 0)` and `drop(behind, 8)`. Nobody says that this room is zeros at first, and `Paged` doesn't ask.
- What changes in the proofs: `main_area` has three areas of its own in place of two, and `RoomFor` says of the new one what it says of the others (it may be written, it is apart, and no memory from Linux comes there). Then `setup`, `Passed`, `ArgsPassed`, `hands_over` and `main_finds` have two cases more.
- `heather build` puts `Paged` in front of an `out: &mut Output` and of any `W: Write` that isn't `errors`, and flushes it before the end and before an `Err` is told. A program that shows something and then waits for an answer has to flush too, or `ask` shows its question too late: `out.flush()`, or the terminal as today.

**Done when** `out.write` in a loop, with `out: &mut Output` or any `W: Write`, makes one call for each 4096 bytes, and `last_first` takes less than a second.
