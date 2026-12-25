---
title: What a program still pays for the page in front of its output
status: open
labels: [native,library,perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

`out: &mut impl Write` has [a page](output-with-a-page.md). Three things are slower than they have to be:

- **The errors have none.** `errors.write(f"cat: {name}: {why}\n")` is a call of Linux for each byte ([`InBytes`](../lib/std/world/in_bytes.hthr)). They have to be seen at once, so their page would be emptied at the end of each `write`.
- **A large text is copied.** `cat` reads 64 KiB and then copies them into the page, byte by byte, for 16 writes. If nothing waits, whole pages could go out from where they are, and in one call. `Buffered` sends each page by itself, so it has to say this first, and `Paged::same` follows.
- **Its two numbers are read and written byte by byte** ([number_in.hthr](../lib/std/text/number_in.hthr)). One instruction can do eight bytes of a `Text`. For short texts, such as the digits of a number, this is most of the work.

**Done when** `cat` of a large file takes about as long as `cat`, and an error is one call.
