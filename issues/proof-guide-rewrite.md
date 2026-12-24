---
title: Write the proof guide anew
status: open
labels: [docs,k1]
area: infrastructure
created: 2026-12-23
updated: 2026-12-23
---

The part of `docs/proof-guide.md` about the previous toolchain was removed on 2026-12-23: 530 dense lines, many about
things that K1 doesn't have. Minus wants a detailed guide, written completely anew and easy to read.

- One task at a time, such as rewriting with an equation or proving something for every list. Each has a short program
  that checks, what the goal looked like, and what happens when it goes wrong.
- The examples are files that the test suite checks, so that the guide can't fall behind.
- Longer explanations go to the design documents.

**First, use the old guide as a list of what was lost.** `git show 4f56c441b:docs/proof-guide.md` has it from line 237 on.
Try each form in K1 and sort it: works, works under another spelling, is better now, or is lost. A lost one gets an issue
with the label `lost-in-cutover`. Bring Minus the short list of what to bring back.

## When

After the notation settles (`docs/library/surface-plan.md`), together with [[k1-book-revision]]. The list of what was lost
doesn't need to wait.
