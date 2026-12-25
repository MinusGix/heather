---
title: Threads join a long module only after a while
status: open
labels: [performance,tooling]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

The checker lets another thread join a module when as much time has passed as loading its imports took, and one more each time that passes again (`PATIENCE` in [together.rs](../crates/k1-modules/src/together.rs)). For an ordinary module that is right, since most are done before.

The proof about a compiled program is one module with much to do: 45 theorems with 21 s of work for [last_first.hthr](../lib/native/examples/last_first.hthr), after 3 s for its imports. On four cores, measured with `--profile` on 2026-12-25:

| | begins after | ends after |
| --- | --- | --- |
| the first thread | 1.7 s | 18.9 s |
| the second | 10.7 s | 18.6 s |
| the third | 12.9 s | 15.7 s |

If all could join as soon as the imports are loaded (`Crew::eager` is there, and only a test sets it), it would take about 9 s in place of 17. `heather build` knows beforehand how many steps the proof takes, since it counted them. So `check_files` could take a word for "much is coming".

That is what is left of the time after an edit: `heather build` takes 34 s then, and 17 of them are this.
