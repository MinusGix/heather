---
title: A match whose arms get a proof about what is matched on can't be read
status: open
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

For the reader. A `match` can hand its arms a proof about what is matched on:

```heather
fn also_at(b: Bool, then: b == true → Bool, x: Bool) → b == x → Bool {
    match x { false => λ e => false, true => λ e => then(e) }
}
```

> `read` can't make code for `x`: the arms of this match are given something whose type depends on it, other than what it is equal to

`a && b`, where `b` needs what `a` says, is written with this function and is read, because there the proof is `Refl()`. What isn't read is
`e` that comes from somewhere else, as a parameter or from a call.

Reading each function of lib/std by itself on 2026-12-24 met this 12 times. None of them is a program: four are the helpers above, four decide a proposition (`decide_by`, `SwissTable::at_of_bit`, `less_dec_case`), and the rest are about
Linux in proofs. So this waits for a real program that needs it.

**What it takes:** `read_split` in [read.hthr](../lib/native/read.hthr) speaks of a value for each constructor. With more arguments it has to speak of a function from them, given the ones that are there. They are proofs or have registers of their own, so the code is the same.

**Done when** `also_at` with a known `then` is read.
