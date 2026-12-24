---
title: What the one-thread theorem assumes is only roughly true of Linux, and no run is shown to meet it
status: open
labels: [native,proofs]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-24
milestone: [nc-programs]
---

`Undisturbed` (`lib/x86/Thread/Assumptions.hthr`) says what a run of Rattle's machine must respect for
`one_thread` to hold. Three things are left open.

**Page tables that another processor changes.** `alone` says that while the thread runs, nobody else writes
its page tables, except to mark an entry accessed or dirty. Linux does more. It can take a page away, or move it,
from another processor while the thread is running, and only then interrupt the thread's processor to
drop its cached lookups. In between, the tables and the cached lookups disagree.

The theorem should still be true there, because the kernel keeps the old page's bytes right until every processor has
dropped its lookup. To say so, `Mapped` and `Cached` have to allow an entry that is being taken away.
Pages that change while the kernel has the thread are already covered: `returns` lets the thread come back
with other frames and other tables.

**Two addresses with the same physical memory.** `Placed.apart` (`lib/x86/Thread/Shows.hthr`) says that different
bytes of the thread are in different places. Linux maps pages that were read and never written to one shared
page of zeros, so two of them are in the same place. It's safe, because such pages can't be
written before the kernel gives them their own memory. `apart` is only needed for a byte that the thread writes,
so it could ask for less: that a place the page tables let the thread write belongs to one address.

**No run is shown to meet the assumptions.** If they contradicted each other, every theorem on top would
say nothing. A proof that one run meets them, even with one processor and no interrupts, would rule that out.
Such a run needs a machine state with page tables, and `Fair` for the whole run.
