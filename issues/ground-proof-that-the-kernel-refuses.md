---
title: "`by ground` makes a proof that the kernel refuses, about lengths of lists"
status: closed
labels: [tactics,ground,bug]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

In `many_one` in [repetition.hthr](../lib/std/parse/repetition.hthr), put this in place of the three lines after `have further`:

```heather
have further: begin.offset < s.end.offset := Cursor::further(by ground(here, rest, len, len_append, append));
```

`heather check` then says "K1 rejected declaration" and underlines the whole theorem. The facts are

```
here: begin.rest == ([x, ..u] ++ v) ++ more
rest: s.end.rest == v ++ more
goal: len(s.end.rest) < len(begin.rest)
```

A tactic may fail, and it may not give a proof that the kernel refuses. The message doesn't say that `ground` made it, so one looks for the mistake everywhere else: six other changes to this proof gave the same message.

I tried to make it smaller. The same facts about plain lists, about a structure with a `rest`, and with one side taken out of an `∃` all check. So something else of `many_one` belongs to it.

[[ground-gives-a-proof-that-the-kernel-refuses]] is another such proof, about an `if` whose branches use a proof. There is no `if` in the facts here, so I don't know whether it is the same mistake.

## Done when

The line above checks, or `ground` says that it can't prove the goal. And a refused proof by a tactic names the tactic.

## Log

- 2026-12-25: Closed. The line checks and is in `many_one`. A value that goes along an equation, `J(λ x (_: a = x) => …, value, eq)`, says where `eq` starts. `ground` replaced `a` there and left `eq` as it was. Now such a value keeps what its equation is about, as a use of a theorem does (`is_fixed`). `other_words_for_a_test` and `witnesses_of_any_type` in its tests were refused for this reason. That a refused proof names its tactic is [[refused-proof-names-its-tactic]].
