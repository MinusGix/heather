---
title: `by read` for a program that reads and writes
status: closed
labels: [k1,native,reader]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For the reader. Whole programs compile, with a theorem from the function to the machine ([design](../docs/native/compiler-design.md#a-whole-program)). But the code in the compiler's language is written by hand in [examples/pass](../lib/native/examples/pass.hthr), 241 lines with their proof. `by read` makes the calls that write (`lib/native/lent.hthr`), so [examples/hello](../lib/native/examples/hello.hthr) comes from its source. What is left is the input and its buffer. What the reader has to turn into what:

| In the source | In the compiler's language |
| --- | --- |
| `out.send(t)` *(works)* | a call of `Given::routine(Given::write(Sink::output))`, with the thing and the buffer. It gives the answer as a word, and the thing |
| `input.receive()` | a call of `Given::routine(Given::receive)`, with the thing and a buffer of the program. It gives the answer, the thing and the buffer |
| the bytes that came | `Op::prefix(w8)` of that buffer |
| `drop(t, n)`, for what is still to be sent | `Op::suffix(w8)` |
| `main(input, out)` | a routine with the parameters `main_params(room, lent)`: the buffer first, if the program has one, and then the things |

Two points where the source and the code differ:

- **`input.receive()` takes no buffer in the source.** The code needs one, and somebody has to say which. For `cat` it is the one that `main` gets. What was in it before doesn't matter, and the proof has to say so.
- **The answer is a word on the machine,** where an error is a number near 2^64, and `Answer` in the source. `pass_right` has the proof for that by hand: `rax = -4` is "try again", and `rax - 1 < 4096` says that some bytes came.

## Done when
`by read` makes `pass_part` from `Pass::main`, and the lines by hand in the example are gone.
