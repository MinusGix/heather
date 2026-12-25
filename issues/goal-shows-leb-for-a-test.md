---
title: A goal shows `leb(Succ(n), …)` where the source has `n < 5`
status: open
labels: [diagnostics]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

A test that stands where a `Bool` is wanted isn't printed as in the source:

```heather
import std::data::bitvec;
fn rank(b: Bool) → Nat { if b { 1 } else { 0 } }
theorem shown(n: u64, h: 1 <= rank(n < 5)): n.toNat() < 5 { ?goal }
```

```text
goal: n.toNat() < 5
context:
  n: u64
  h: 1 <= rank(leb(Succ(n.toNat()), BitVec::toNat(BitVec::ofNat<64>(5))))
```

It should say `h: 1 <= rank(n < 5)`.

The printer can do it for `Nat::le_decide(…).bit`, the answer of an instance: it prints the claim. That is what the refusals of the
reader need ([[reader-refusal-shows-a-decider]]). Here the instance is gone, and `leb(…)` is what it computes to. So either the hypothesis keeps the
instance's answer as it was written, or the printer also knows `leb(Succ(a), b)` as `a < b` and `leb(a, b)` as `a <= b` where a `Bool` is wanted. What is
printed has to read back as an equal term.
