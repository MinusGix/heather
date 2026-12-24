---
title: Arena cells for lists of any encoded element, and for binary trees
status: closed
labels: [native,memory,datarepr]
area: heather-in-heather
milestone: [nh-heap]
created: 2026-11-02
updated: 2026-12-24
---

`lib/native/native_arena.hthr` represents `List<List<BitVec(8)>>` (a file's
lines): a cell is the next cell's name, the payload's length and the payload
(docs/native/native-heap-arena-design.md §4). Two generalisations wait on a customer
that holds something else (docs/native/native-heap-arena-design.md §4.2):

- **Encoded elements.** A list of any `A` with an encoding into bytes whose
  round trip holds (`decode(encode(x) ++ rest) = x`, the shape of
  `read_arena_word`): the same cell with the encoding as payload, the same
  `extend_abs` and `cons_abs`, the round trip in place of `take_whole`.
- **Binary trees.** A node cell with two names and a payload; both children
  are below the node, so the name is fuel enough again, and the laws are
  extension and the node image with two recursive reads.

## Done when

Both have `abs`, `inv` and the extension and image laws proved in
`native_arena`, and a builder tool over each (a word list, a tree) runs.

## Log

- 2026-11-05: gardener: cites a file it shares with [[datarepr-guarded-images]] (`lib/native/native_arena.hthr`); [[runtime-fn-arena-lists]] (`lib/native/native_arena.hthr`).
- 2026-11-20: Survey docs/surveys/layout-rewrites-survey.md §3.1/§3.4: derive the list and tree cells from canonical shapes plus steps; the line cell's length field is a cached len of the payload, statable as an image law giving len a certified constant-time Impl.
- 2026-12-24: Closed: merged into [[datarepr-separation]]. Lists of any type and trees in cells are in the target
