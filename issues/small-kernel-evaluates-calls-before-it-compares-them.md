---
title: The small kernel evaluates two calls to the end before it compares them
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

The small kernel evaluates two calls to the end before it compares them. Of the 191 proofs of the heap and its table that it doesn't finish
in 5 million steps, some 70 go away if two calls are compared like this, before either is evaluated:

- The same function on both sides: compare the arguments first. That is the exception of [question 101](../docs/questions.md), which recommends no.
- Otherwise unfold only one side, the function that was defined later. Its definition may use the other one, and then both sides start with the same name. An example is `pattern_at(a, b, c)` against its own body.

This is about the order of work, and a yes still comes from the ordinary rules. The memory session's version has 50 lines more. Measured on top of the change in
[[small-kernel-opens-numbers-under-succ]]: 439 unfinished in `the_rest_of_std` in place of 579, in 100 seconds in place of 114.

Most of the 120 of the heap that are left even then compute with numbers in words: [[small-kernel-doubles-its-work-with-each-bit]].

## Done when

Question 101 is decided, and the change is in the small kernel or this is closed with that decision.
