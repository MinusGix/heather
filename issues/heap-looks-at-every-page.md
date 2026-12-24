---
title: The heap goes over one word for each 64 pages to find a page
status: open
labels: [library, memory]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

`Pages::take` in [pages.hthr](../lib/std/memory/heap/pages.hthr) looks for a page with `first_set` over the rows of the table. A row has the bits for 64 pages. For 1 MiB that is 4 words, and for 1 GiB up to 4096, 144 bytes apart. If the class has no page with room, it does the same once more for a free page.

It ends at the first bit. So it is slow when the pages in front are full, which is what a program looks like that holds much.

## What would help

One more level: a bit for each row that isn't 0. Then it is 64 words for 1 GiB, and with a third level 1 or 2.

- What such a bit has to be follows from the row, so the table still depends only on what is in use (`same_table`). A hint such as "begin at the page of the last request" would lose that.
- `settle` writes one more word for each level.
- `Right` gets one more line, and `first_set` is used twice. `place_for` is the only one that searches for pages.

## Done when

`take` looks at no more than some 30 words for 1 GiB, and `take_right` and `take_same` hold as before.
