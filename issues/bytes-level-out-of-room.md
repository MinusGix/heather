---
title: Say how much stack a recursion needs, and stop cleanly without it
status: open
labels: [native, x86, ownership, lost-in-cutover]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-26
updated: 2026-12-24
---

A function that calls itself needs stack in proportion to how deep it goes:

```
fn fibonacci(n: u64) → u64 decreases n.toNat() { if n < 2 { n } else { fibonacci(n - 1) + fibonacci(n - 2) } }
```

It is in `lib/native/examples/recursion.hthr`. The reader takes it, and the way down doesn't compile calls yet
([[x86-calls-stack-frames]]). When it does, a theorem about it has to say how much stack is enough, and the program has to do something sensible when there
is less. In the previous toolchain both worked: a recursion that added up *n* numbers gave 55 for 10 with 4,096 bytes of stack, stopped with exit code 139 with 200 bytes,
and was refused while compiling when 16 bytes couldn't hold even one frame.

## What should happen

`docs/native/compiler-design.md` §14 has the four ways to run a recursion. This issue is the last two.

- **A known depth.** The measure after `decreases` often bounds it: `fibonacci(n)` goes `n` deep. The theorem then has a condition such as "the stack has 24 bytes for each step".
- **It must be the depth of the calls**, not how often anything is called and not the rounds of a loop. The old proof counted loops and calls together at first. A loop with a million rounds
  that calls a small function then asked for a million frames.
- **No known bound.** A test for room, and running out is an outcome that the caller or the
  system sees, never a write below the stack. The test is needed only at calls that can come back to the same function.
- **The theorem covers it**: the program gives the right answer, or it stops in this one way, and it stops only if the
  stack was too small.

## Done when

`fibonacci` compiles with a theorem that names the stack it needs, a recursion without a bound stops cleanly in a test with a small stack, and
a function with a long loop around a call asks for one frame.

## Worth reusing

`docs/native/runtime-fn-recursion-design.md` (§3 to §5: where the bound comes from), and `bytes_level_levels.hthr`, `bytes_level_guards.hthr`
in `git show legacy-final-2026-12:lib/native/bytes_level/`.

The text before the move to K1: `git show legacy-final-2026-12:issues/bytes-level-out-of-room.md`.

## From merged issues

- [[call-contract-tracks]]: For a program that never ends, the claim is about each finite part of its run: what the code has done so far is what the source does so far. A claim only about finished runs says nothing there.
- [[runtime-fn-recursion]]: The user can prove a better bound than the measure gives: a quicksort that calls itself on the smaller half first goes `log2(n)` deep, and its measure only says `n`. In the old toolchain each such function had a theorem `f::depth`, the bound could be given by hand, a closed program worked out its own, and `compile-x86 --stack 1048576` checked the room once at the start. A second program to try: checking nested brackets, where an input that is too deep gives the answer "no room".
