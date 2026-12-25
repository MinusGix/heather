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
4. ~~A second page for a program.~~ Done on 2026-12-25, below.

`examples/world/cat.hthr` and `hgrep.hthr` compile as they stand.

## How it is

`fn main<W: Write>(out: &mut W)` gets a page in front of its output, and nothing in the program says so. `heather build` empties it at the end, also if `main` returns an `Err`. If that fails, the program says so and has the status for an error, whatever `main` has returned.

| | writes before | now |
| --- | --- | --- |
| `hgrep rose` in 3 MB | 6,396 | 127 |
| `last_first` with 200,000 numbers | 1.3 s | 0.02 s, 315 writes |

- **`Paged` is only the page.** How many bytes wait, and what went wrong before, are two numbers behind its first 4,096 bytes ([number_in.hthr](../lib/std/text/number_in.hthr)). With fields for them, each call and each loop carried five words along, and `main` of `cat` and `hgrep` needed 126 and 137 million steps of the 100 million that one proof may take. With two words it is 95 and 97 million.
- **`out.write(f"{n} lines\n")`** goes into the page part by part, for any number and any error (`Paged::says_number`, [parts.hthr](../lib/std/world/parts.hthr)).
- **It is proved to be `Buffered`:** `Paged::same`, `Paged::write_append` and `Paged::flush_same`, and a page of zeros is an empty one (`Paged::begins`).
- **`out: &mut Output` stays without a page.** That is Linux itself, so each `write` is a call, which is what a program wants that shows something and then waits for an answer.
- **Where it lies:** a program that also reads has a second room for it (`Native::Room::behind`), and else it's the first one.

## What's left

- The errors have no page, so `errors.write(f"cat: {name}: {why}\n")` is a call for each byte ([`InBytes`](../lib/std/world/in_bytes.hthr)). For them a page has to be emptied at the end of each `write`.
- A text of whole pages is copied, though it could go out from where it is if nothing waits. For `cat` of a large file that is the difference to `cat`.
- The two numbers are read and written byte by byte. One instruction for eight bytes of a `Text` would do.
- A loop with a number for its start and its end in the source is worked out by the kernel ([[constant-in-main-is-computed-by-the-kernel]]), and with a page that takes longer.

## Before that

**What a page is worth:** `last_first` of the memory session prints two million numbers in 42 seconds, and 38 of them are Linux's, since each number and each newline is a call. `hgrep` makes 6,400 calls for 3 MB. So each program with an `Output` should get one, and not only those that ask.

**Where the page can lie,** looked at on 2026-12-25:

| | For | Against |
| --- | --- | --- |
| a second room at the start (`Native::Room`) | no call of Linux, nothing can fail, and `Paged` works as it is | a third area beside the room and the stack, in about twelve functions of `machine/main.hthr`. And a seventh word for the arguments, where six come in registers: the address of the stack comes twice today (`from`, and the buffer) |
| a part of the memory from Linux | the same memory for the page of a line that is too long | words of 64 bits today, no bytes, and no `write` from there. Linux can refuse |
| one room, cut in two | the start stays as it is | two parts of a buffer have one version, so a change to one makes the other old |

*Recommended:* the first. It is what `main` of every program needs, whatever happens to the heap.

**How the second room goes in,** after reading `machine/main.hthr`, `room.hthr` and `machine/arguments.hthr`:

- `Native::Room` gets `behind`: the bytes of a second room, right behind the first. Only a program that has a first one has a second one, so that there are two new cases (with arguments and without) and not eight. A program with nothing but an output has its page in the first.
- `main` gets three buffers: the page of its input or disk (RDI, RSI), the second room (RDX, RCX) and the stack (R8, R9). C's convention stays as it is.
- *The seventh word goes into the second room.* With arguments, `main` also needs the address of the stack, `from`, since Linux gives the texts by address. The start code stores RSP in the first 8 bytes of the second room, and the page begins behind them. In Heather that is `Arguments::word(behind, 0)` and `drop(behind, 8)`. Behind it are zeros.
- What changes in the proofs: `main_area` has three areas of its own in place of two, and `RoomFor` says of the new one what it says of the others (it may be written, it is apart, and no memory from Linux comes there). Then `setup`, `Passed`, `ArgsPassed`, `hands_over` and `main_finds` have two cases more.

**Done when** `out.write` in a loop, with any `W: Write`, makes one call for each 4096 bytes, and `last_first` takes less than a second.
