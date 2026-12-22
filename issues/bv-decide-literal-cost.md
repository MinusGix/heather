---
title: bv_decide: cheaper hinted literals in the LRAT checker
status: open
labels: [bitvec,solver,tactics,perf]
area: tactics
created: 2026-11-17
updated: 2026-12-22
---

Each hinted literal costs a few hundred kernel steps: a lookup of its variable in the assignment trie, a lookup of the hinted clause by id in the formula trie, and an assignment rebuilt per unit (`lib/std/tactic/lrat.hthr`, `rup`, `hinted`). Every claim pays it.

Ideas: check a chunk against one assignment every step extends rather than building it from `MEmpty` per step; number variables and clause ids so what is used together sits close (shorter trie paths); measure which of the two lookups dominates first. Measured and rejected: a big `Nat` bitmask as the assignment (division by large powers of two is slow in the kernel; a fast bit test would be a kernel acceleration question, [[kernel-acceleration-policy]]).

Parent: [[lrat-certified-bitvector-decision]].

## Log

- 2026-12-22: K1 uses the bitmask that was rejected above, because words are packed there: a clause is one word with two bits per variable, combined 64 bits at a time. A hint costs a few hundred kernel steps for small circuits and about a thousand at 1,700 variables, where each clause is 3,400 bits long. The remaining limit is several shifts by an unknown amount in one 64-bit goal, such as `((x >> k) << k) >> k == x >> k`. It has 1,690 variables, 9,029 learned clauses and 112,779 hints, and needs more than the 100 million steps a declaration may take. At 32 bits it takes 26.8 million. Fifteen solver settings didn't change that. Ideas: prove each layer of the shifts equal before the next one, so that the refutation stays local; number variables so that a clause only spans the words it mentions; let a certificate span several declarations.
