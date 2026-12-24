---
title: An output with a page, so that programs can write texts that are computed
status: open
labels: [k1,native,library]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-24
updated: 2026-12-24
---

```heather
errors.write(f"cat: {name}: {why}\n")?;
```

A compiled program can't do this. The text is `b"cat: " ++ name ++ b": " ++ …`, a new list, and code has no place for one. Nor can it have `Buffered`, which joins what waits with what comes (`waiting ++ t`).

**The idea:** a buffer for which it makes no difference how a text is cut. Then `write(a ++ b)` is `write(a)` and then `write(b)`, by an equation, and nobody has to join anything.

`Buffered` isn't like that today. It sends what waits when the next text doesn't fit, so how much goes out in one call depends on how the program cuts its texts. *Example,* with a page of 4 bytes: `write(b"abc")` and `write(b"de")` send `abc` and later `de`. `write(b"abcde")` sends `abcde`.

**It should send full pages, always.** Then both send `abcd`, and `e` waits. In Heather:

```heather
// What waits is shorter than a page. After a trouble nothing waits, and nothing is sent any more.
theorem Paged::write_append(out: Paged<W>, a, b: Text): out.write(a ++ b) = (out.write(a) and then out.write(b))
```

- The state is equal and so are the calls, one by one. So this can be a `rule theorem` that the reader uses, and it says nothing about Linux.
- `write(t)` for a text that is there copies it into the page. If nothing waits and `t` has whole pages, those can go out from where they are. So `cat` copies nothing for a large file, as today.
- `f"…"` is a row of `++`, and each part is a text that is there or a number. Numbers need code for `decimal`, which is a loop that writes digits from the back of the page, or digit by digit as in `lib/std/memory/examples/primes.hthr`.

**Errors have to be seen at once,** so for `errors` each `write` ends with sending what waits. *Example:* one call for `cat: roses: no such file\n`, where five short writes would be five calls. The law holds inside of one `write`, which is what `f"…"` needs.

**What it takes**

1. `Buffered` in `lib/std/world/write.hthr` sends full pages. `Given` and `Buffered::given` are about texts however they are cut, so what programs prove with them stays.
2. The equation, and for the compiler a page that is a buffer and a count.
3. A second page for a program: `Native::Room` has one, and an input or a disk takes it.

**Done when** `examples/world/cat.hthr` compiles with its `errors.write(f"…")?`, up to the arguments.
