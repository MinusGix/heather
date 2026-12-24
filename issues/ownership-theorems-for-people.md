---
title: 4,350 lines about ownership that the theorem about the machine doesn't use
status: open
labels: [ownership,native,proofs]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

`references_right` and `passes_so_runs` say that a program that passes the check does on the machine what its code says. Six files in
`lib/native/owning/proofs` aren't imported by them:

| Files | Lines | What they say | Who relies on it |
| --- | ---: | --- | --- |
| `settles` | 1,467 | The search for what a loop keeps always ends (`never_restless`) | who reads the messages: the check never says "I gave up". Without it the check is just as safe |
| `turns_right`, `call_turns_right`, `one_at_a_time` | 1,940 | Two references are apart, or both only read, or using one of them ends the other | the sentence in §2 of [the design](../docs/language/ownership-k1-design.md) that a programmer is told to rely on. `reads` is built on it |
| `alike`, `reads` | 941 | A routine that is lent `&x` does the same as with a copy of `x` | nothing yet. The reader needs it as soon as it writes `&` in place of a value ("A plain parameter: whichever fits") |

**Proposal:** keep them for now. They cost nothing when a program is checked, and each is a promise of the design. Nothing new
should be built on them. If owned blocks with a name for good replace the trees, they go together with the rest, except that the sentence
about two references then has to be proved for blocks, or be taken out of the design.

## Done when

References into blocks (`&mut v[i]`) are designed. Then it is known which of the three are still wanted.
