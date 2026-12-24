---
title: "`changes disk, out;`, so that a theorem needn't say what stays the same"
status: open
labels: [design, proofs, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-proof-modularity]
---

Minus, 2026-12-24, about `cat_joins` in [the sketch of cat](../docs/library/cat-after.hthr): "having to explicitly reproduce errors is kinda eh, in some sense that's something we want to just let pass through us."

A function that is lent four things and changes two of them has a theorem with two lines that say nothing happened:

```heather
answer = Ok(true)
∧ out.text = was.out ++ texts.flatten()
∧ errors.text = was.errors            // nothing was written there
```

If one leaves the line out, the theorem doesn't say it, and whoever calls `cat` has lost what they knew about `errors`. So it can't just be dropped.

## Proposed

```heather
{
    changes disk, out;
    let was := out.text;
    let answer := cat(&mut disk, names, &mut out, &mut errors);

    answer = Ok(true) ∧ out.text = was ++ texts.flatten()
}
```

- **It stands for the missing lines:** for each thing that the block lends and that isn't named, `errors = errors before`. That is stronger than the line about the text, since it is about the whole thing, and simpler to use: `rw` puts the old one in place.
- **What is named and not described** (`disk` here) may have changed in any way. The reader sees that the theorem leaves something open.
- **A part can be named:** `changes app.out;` leaves `app.log` as it was.
- **Without `changes`** a theorem means what it means today. Nothing is assumed silently.
- **The proof gets one goal for each,** and for a function that never touches the thing it is `Refl()`.

A theorem that uses another one gets these equations with it, and `ground` rewrites with them by itself. That is what makes "it passes through us" true for the caller as well.

Dafny has the same idea under the name `modifies`. There it is asked of every method. Here it is offered, since a function without `&mut` for a thing can't change it anyway, and its type says so already.

## Questions

- Should the compiler find it by itself for simple cases, "`cat_joins` never touches `errors`", and offer to add the line?
- Does `changes` also help at a loop: "this loop changes `out` and `fine`"? That is known from the text of the loop, so it could always be there ([[proofs-that-follow-the-program]]).
  *Answer:* it is there already. What a loop never assigns isn't part of its state. For what it assigns only in some rounds, such as `errors`, one says when: `now.fine → now.errors = errors`
  ([the design](../docs/tactics/proofs-that-follow-the-program-design.md#what-a-loop-doesnt-change)).

## Found by trying it

`cat_joins` with `changes disk, out;` doesn't follow from `cat_tells`, as the sketch says. `cat_tells` speaks about the *text* of `errors`, and `changes` promises that `errors` itself is as before. For any `E: Write`, two values with the same text may differ.
The stronger fact is true and has its own short proof: `one_is_quiet` and `cat_is_quiet` in [cat.hthr](../examples/loops-sketch/cat.hthr), checked for the `cat` of today. So `cat_joins` needs that lemma, or `cat_tells` says it too.

## Done when

`cat_joins` checks as written, and a theorem about `main` that uses it knows that `errors` is as before, without a line about it.
