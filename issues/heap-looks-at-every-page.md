---
title: The heap goes over one word for each 64 pages to find a page
status: closed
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

## Log

- 2026-12-24: Closed with one more level. Over 64 rows there is a word for each set, with a bit for each row that isn't 0. `page_in` in [pages.hthr](../lib/std/memory/heap/pages.hthr) looks for the first of these words that isn't 0, and then at one row. `Topped` in [right.hthr](../lib/std/memory/heap/right.hthr) says what the bits on top are, `page_in_is` that the search is right with them. `take_right`, `take_same` and all theorems behind them say what they said.

  `put_page` writes only if the bit changes, so most requests write no word more than before.

  The number of words is up to 65 for 1 GiB, and not 30. I leave it at that because of the time. The search in C, with words at the same distances and the only page at the end:

  | pages | one level | two levels |
  | --- | --- | --- |
  | 256 (1 MiB) | 3 ns | 3 ns |
  | 4096 (16 MiB) | 44 ns | 4 ns |
  | 65,536 (256 MiB) | 530 ns | 11 ns |
  | 262,144 (1 GiB) | 2300 ns | 44 ns |
  | 1,048,576 (4 GiB) | 9800 ns | 120 ns |

  A third level would help from some GiB on.
