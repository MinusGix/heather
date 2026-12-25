---
title: The pages of the race conflict in every merge of two sessions that ran it
status: open
labels: [tooling]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

`scripts/race` writes about 42 files in `bench/results`, with the date, the commit, the processor and the times. If two branches have run it, all of them conflict, whatever has changed. Whoever merges takes one side of all, and the next run writes them anew. On 24 and 25 December that happened in at least four merges of one branch.

What the pages say is mostly the same, but for noise and for what the last change did. `history.md` is the one file where both sides have something to keep, and one side is lost.

*An idea:* `history.md merge=union` in `.gitattributes`, as for the lists of unfinished proofs, and the pages for the programs are only written for a run on master, or with a flag. A branch would show the difference to them and not write it.

## Done when

Two branches that both ran the race merge without a conflict in `bench/results`.
