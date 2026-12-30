---
title: Recheck proofs after checking only part of their imports
status: closed
labels: [correctness,testing]
area: infrastructure
created: 2026-12-30
updated: 2026-12-30
---

An importer’s last check can predate its dependencies’ most recent receipts. On clean master `5fcd8dd7a60c21f2f86a976e6cc8071cbf961326` both of these checks accepted an invalid proof with a warm cache. Fresh checks refused the same proof at `Refl()` in both cases.

1. Check a module proving `f(x) == x` with `f(x) = x`. Change the body to `Succ(x)` and check just the definition. Add an unrelated function in the same module. Check the theorem again.
2. Import the definition through an unchanged middle module that calls `f`. Repeat the change and the check of just the definition. Now check the theorem again without a second edit.

The first misses the earlier edit when applying a change summary. The second can lose that edit when an intermediate module is reopened and computes the summary for its own users. Both matter when checking individual files. The JavaScript importer encountered the second case while testing the inclusive sign threshold in `BigN::signed`. The altered function was well typed in isolation but the proof relating it to a bit vector had to fail.

A change summary must account for every change since the consumer’s receipt. Keep the shortcut for irrelevant edits when the starting versions agree. Check that a failed run and a subsequent repair also give the same answer as a fresh check.

## Resolution

The scheduler saves the offers it started from. It checks that they reproduce the consumer’s old stamp before reusing a receipt on the strength of a change summary. It also makes this check when reporting the changes of a reopened module to its users. When it cannot establish the starting point it requires a full recheck.

Both cases now fail in the same place with either cache, fail again on a second attempt, and succeed after repairing the definition. All 12 receipt tests passed, including skipping unrelated changes. The JavaScript mutation test passed with the original inclusive threshold and rejected the edit to a strict comparison.
