---
title: "Comparing a name with what an instance is about opens both sides completely"
status: open
labels: [elaboration,classes,performance]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`Reader(numbers(), …)` is compared with the rule for `then(?p, ?q)`. One step on each side is enough: `numbers()` is `open().bind(λ _ => …)`, and `then(?p, ?q)` is `?p.bind(λ _ => ?q)`, so `?p` is `open()`. But `?p` comes out as `Parser::mk(λ text begin => …)`, with everything in it unfolded: 409 nodes in place of a name.

- All goals below that are as large, and each rule is compared with them.
- A size says little about whether a need is a part of its goal. The search in `crates/elab-v2-arena/src/instance.rs` therefore gives much room (`is_part_of`) and refuses a goal that is there already (`looks_like`).

To see it, print the goals in `search_with` for [parse_numbers.hthr](../examples/compiler-sketch/parse_numbers.hthr).

## Done when

- `?p` is `open()` there. The one that was declared later is opened first, and one step at a time.
- The search asks for less room, and the check of that file is faster.
