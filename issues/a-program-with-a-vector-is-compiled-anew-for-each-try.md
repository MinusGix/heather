---
title: With a vector, each try of a build compiles all routines anew
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

`hgrep` with folders takes 3 minutes 15 seconds for its first build, on 4 cores, and 25 seconds for each one after that. The first one has four tries: `start` is too much for one proof, then `search_all`, then `each_path`, and with `visit` cut out it fits. Each try takes about 40 seconds.

**A program without a vector pays less for a try.** What the kernel has worked out is kept by its content, and the routines that didn't change are found again. With a vector they do change: the memory is put into each of them with the list of *all* routines of the program (`plans_of(olds)` in [program_on_linux.hthr](../lib/native/owning/program_on_linux.hthr)), and one more routine makes that another list. So 38 routines with 1,000 million steps are compiled four times.

**What would help:**

- The step for one routine only needs the plans of those that it calls. If it got a list of just these, its content would stay.
- What is too much is known sooner if `start` and what was cut out last are compiled first. The routines that they call need none of that, but the facts about them (`Facts`) are needed.
- Two routines at once: for `each_path` the parts that it calls in its loop are the only ones that can help.

**Also:** `start` takes 78 million steps for `hgrep`, and 22 for a `main` that only calls `search_all`. The arguments are the rest. Each way out of a call that can run out of memory costs about 15 million there.
