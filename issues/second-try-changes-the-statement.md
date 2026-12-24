---
title: A second try at a proof changes how its statement is written
status: open
labels: [elaborator,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

If a proof fails, the elaborator tries the whole declaration once more, starting with what is expected of a call (`retry_forward` in `crates/elab-v2-arena/src/lib.rs`). That second way also elaborates the
*statement* again, and can write its types differently. Both statements are the same for the kernel, but not for what compares them by how they are written: `read` finds its rules like that, and `h.trans(g)`
and `rw` compare terms too.

Found on 2026-12-24 with `scripts/equations`. In `lib/native/forms.hthr`, the theorem `at` is a rule for `read`:

```heather
{ (along(|n: Nat| n < len(xs), flip(p), h), chain(…)) }    // today
{ (along(|n: Nat| n < len(xs), p, h), chain(…)) }          // a proof of `a = b` is enough where `b = a` is expected
{ (along(|n: Nat| n < len(xs), p.symm, h), chain(…)) }
```

All three check. With the second one, `lib/native/examples/sort.hthr` and some fifteen other files say "`read` can't make code for `xs`". `heather wire` shows why: in the statement, `BitVec(bits(w))` became the type that
`takes(Op::load(w))` has at this place, and the arguments of `Computes` are spelled through it. With `p.symm` the statement is the same as before.

So the author of a proof can break a file far away, and nothing at the proof says so.

That the second try is the reason is from reading the code and from the two terms. I haven't switched it off to see.

## What to do

The second way should only be for the proof: elaborate the statement once, keep it, and use it for every try. If the statement itself needs the second way, that is found before any proof is looked at.

Until then, `scripts/equations` doesn't use the bare `h` in files with a `register`.

## Done when

The second spelling in `forms.hthr` gives the same declaration as the first, but for the proof, by `scripts/same-terms`.
