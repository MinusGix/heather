---
title: A theorem that needn't say what stays the same
status: open
labels: [design, proofs, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-proof-modularity]
---

Minus, 2026-12-24, about `cat_joins` in [the sketch of cat](../docs/library/cat-after.hthr): "having to explicitly reproduce errors is kinda eh, in some sense that's something we want to just let pass through us."

`cat` is lent four things. The theorem about the good case is about `out`, and had a line more, `errors.text = was.errors`, so that whoever calls `cat` still knows it.

## Now: one full theorem, and small ones that follow from it

Minus: "can we define cat_joins in terms of cat_tells then?" Yes, and then the line isn't needed.

- **`cat_tells` is the full one.** It says what happens to each thing in each case. For files that are all whole its line about `errors` *is* "nothing was added", since no file has a complaint.
- **`cat_joins` says only what somebody asks about,** and follows from `cat_tells`. It is silent about `errors`. Whoever needs that takes `cat_tells`.

**What it asks of the full theorem.** It has to say when the bad case can happen. The first sketch said only "`Err`: what arrived is a beginning". From that nobody can conclude that there is no `Err` when the output takes everything. Now it says that there was no room. That is the general rule: a case that a caller
wants to exclude needs its reason in the theorem.

## Turned down: `changes disk, out;` in the statement

It stood for "everything else is as before". Minus: "I don't wholly like the changes syntax. It feels like wrong layer". The right layers are there already:

- **What a function can never touch, its type says.** Only what it takes as `&mut` can change. If a function gets `errors` and never uses it, it shouldn't take it.
- **What it leaves alone in some cases** is a fact about values, and belongs into the case.

## Still open

A function with ten things that it may change, and a theorem about each path. Then the full theorem is long, whatever the form. Two ways to look at when there is such a program: one struct that holds the ten (`app`), with `app.log = was.log` found by computing. Or a pure function that says what the program adds, as `new` in the sketch, with all other theorems about that function
([[linked-views]]).

## The same text isn't the same value

Found when the proofs were tried ([the design](../docs/tactics/proofs-that-follow-the-program-design.md#what-a-loop-doesnt-change)): `cat_tells` speaks about the *text* of `errors`. For any `E: Write`, two values with the same text may differ. Whoever needs that `errors` itself is as before has a theorem of its own,
`cat_is_quiet` in [cat.hthr](../examples/loops-sketch/cat.hthr), checked for the `cat` of today: `fine = true → errors = was`.

At a loop nothing is needed. What it never assigns isn't part of its state. For what it assigns only in some rounds one says when: `now.fine → now.errors = errors`.
