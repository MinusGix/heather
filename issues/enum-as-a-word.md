---
title: An inductive type whose constructors are given numbers, such as an exit status
status: open
labels: [native,language]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

Minus, on how `main` says which status an error has (question 168): "I do think it'd also work as just an enum with repr of u8 if we supported that".

**Today** `main` returns a number, and `main::failed` says which one an error has:

```heather
fn main::failed() → u8 { 2 }

fn main(…) → Result<u8, Error>      // 0, 1 or 2
```

**With names for the numbers** the type says what the program can answer, and nobody has to remember what 1 means:

```heather
inductive Status: u8 { Found = 0, NotThere = 1, Trouble = 2 }

fn main(…) → Result<Status, Error>
```

What this needs:

- **A number for each constructor,** all different, checked where the type is declared. From that come `toWord`, `ofWord: u8 → Option<Status>` and that one undoes the other.
- **The reader** keeps such a value in one word. That is a case of [a type that says how it is kept](../docs/native/representations-design.md) (questions 27 and 28), with the simplest possible `put`.
- **Which constructor an `Err` is.** `main::failed() → Status { Trouble }` does it, so nothing of 168 goes away.

It isn't only for `main`: the numbers of Linux's errors, the tags of a file format and the opcodes of an interpreter are the same thing. The [interpreter in the race](../bench/programs/interpreter/interpreter.hthr) asks `what == 0`, `what == 1` and so on, in a row of `if`s.
