---
title: State and prove how much work a program does
status: open
labels: [semantics,metatheory,design,research]
area: heather-in-heather
milestone: [none]
created: 2026-09-24
updated: 2026-12-24
---

Heather can prove what a program returns and not how much work it does. Someone who writes a sort
wants to state that it makes at most `n · log n` comparisons. Someone who changes the compiler wants
to state that a loop got no more instructions.

This is a question to look into, and not planned work. The paper to start from is *A cost-aware
logical framework* (Niu, Sterling, Grodin, Harper, POPL 2022, `docs/papers/2107.04663.pdf`), with its
successor decalf (arXiv 2307.05938). There, cost is a `step` that a program performs, and a theorem
says that a program's answer can't depend on its cost.

A short note should answer:

1. Can that separation of answer and cost be a definition in the library, or does it need a change
   to the type theory?
2. What does a theorem about compiled code count? The views in `lib/x86/Thread` go one instruction at
   a time, so a number of instructions is easy to state. Time is not, since the model has none.
3. How does one example look: Euclid's algorithm or merge sort?

[[memory-bound-certificates]] is about the memory that a program uses, which is a cost too.

The text before the move to K1: `git show legacy-final-2026-12:issues/cost-aware-semantics.md`.

## Log

- 2026-12-24: Answered by `docs/library/cost-design.md`. The separation is a definition in the library and needs no change to the kernel: what is counted is an operation that is lent to the program (`Operation` in `lib/std/cost/operation.hthr`). The program's behaviour is its run with `Plain`, its cost the run with `Counting`, and one theorem covers both. The examples are merge sort and Euclid, and binary search, a growing vector, a binary counter and union-find beside them. This can be closed when Minus has answered question 190.
- 2026-12-24: Minus asked whether questions asked are the "real" complexity, and finds the lent form hard to apply to real code. They aren't the running time: `xs[middle]` in a linked list walks. The proposal is now that the running time of a function is the number of operations of
  its compiled program, `lower_bound::native.time(xs, n, c) <= 9 * (n.log2() + 1) + 3`, for ordinary code ("Is that the real complexity?" in `docs/library/cost-design.md`, question 190). Next: a trial with `lower_bound`.
- 2026-12-24: The lent form is gone. A program is written plainly, a loop is counted from outside, and a function that calls itself has one beside it that counts (`merge_sort::comparisons`). The two views are `merge_sort` and `merge_sort::counted`, with the theorem that they give the same list ([written.hthr](../examples/loops-sketch/counting/written.hthr)).
