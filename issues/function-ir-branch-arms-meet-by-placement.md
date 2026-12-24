---
title: Prove that every supported program gets a register plan
status: open
labels: [native,x86,ir,proofs]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-11
updated: 2026-12-24
---

`compile` chooses registers with a program that nobody has to trust, and a test accepts or refuses the choice. If it refuses,
the answer is `ok = false`. Nothing says that this can't happen to the next program:

```
fn pick(c: Bool, a, b: u64) → Pair<u64, u64> { if c { (a, b) } else { (b, a) } }
```

Here the two ways want `a` and `b` in each other's places. This one compiles today. The old compiler refused programs like it and only said
that they were refused.

## What should happen

Every program that the compiler supports gets a plan, and that is a theorem. `docs/native/compiler-design.md` §10 has the idea ("How a plan can never fail"):
give each word its own place on the stack and compute through two or three registers that hold nothing in between. `assign` accepts that plan by the same recursion
as `assign_right`. `compile` takes the good plan when it passes and this one otherwise, and `ok` goes from the theorem.

Minus wants this proof before the compiler takes plans from outside (§19, question 13).

Until it is there, a refusal says which value it is about, where it was, and where it was expected.

## Programs that the old compiler refused

They make good tests:

- the two ways of a branch leave two results crosswise, as in `pick`
- one way makes a result with a call and the other doesn't
- a loop that carries twelve values and calls a function with six arguments
- two spans and a count compared in one loop (`differ_from`)

## Done when

The theorem has no `ok`, or only the condition that code and frame are smaller than 2 GiB, and the four programs are in
`lib/native/examples`, those with calls after [[x86-calls-stack-frames]].

The text before the move to K1: `git show legacy-final-2026-12:issues/function-ir-branch-arms-meet-by-placement.md`.

## From merged issues

- [[planner-branch-output-from-call]]: When one way of a branch makes the result with a call, it arrives in `rax`, and the other way has it elsewhere. The old planner lost it when `rax` was taken by something else after the join.
- [[native-emission-total]]: The later steps should take the *proof* that the plan passed and return code, instead of testing again and returning an `Option`. In the old compiler every step could fail, and each caller had to handle a failure that never happened.
