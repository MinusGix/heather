---
title: Show the changed statements and kernel lines of a branch on one page
status: open
labels: [tooling,meta,review]
area: infrastructure
created: 2026-11-02
updated: 2026-12-24
---

[The agent policy](../docs/agent-policy.md#5-review-where-errors-can-hide) says what a person should read: every line of the
kernels, and in the library what definitions, theorems, classes and axioms *say*. The kernel has checked the proofs. A diff on
GitHub shows everything alike, so the two lines that matter are between two thousand that don't.

## What is wanted

For a branch compared with master, on one page:

1. **Statements**: each new or changed theorem, definition, class and axiom of `lib/`, without the proof. A changed statement
   is shown before and after.
2. **Kernels**: every change in `crates/k1` and `crates/k1-arena`, in full.
3. **What the author is least sure of**: file, lines and one sentence each.
4. **The rest**, by kind, one line each.

For example, a branch that proves `gcd_comm` and changes `divides` shows two entries under 1:

```
new      theorem gcd_comm(a, b: Nat): gcd(a, b) = gcd(b, a)
changed  fn divides(a, b: Nat) → Prop
```

## Work

- A command that prints the declarations of a file with their statements and without proofs. `heather` has none today:
  `heather parse` prints a count, and `heather wire` prints kernel terms. An editor and an index of the library can use the same
  command, so look at the language server's design first.
- A script that runs it on both versions of each changed file and compares the output.

The first version: `git show legacy-final-2026-12:issues/review-by-trust-boundary.md`.
