---
title: C can pass words that make no Option, and nothing tests it
status: open
labels: [native,compiler]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` tests what a caller without proofs has to be right about, and for a struct with a proof inside it does so since 2026-12-24 ("Who makes sure of a precondition" in
`docs/native/compiler-design.md`). An argument with several constructors is only assumed to be right:

```heather
fn or_zero(o: Option<u64>) → u64 { match o { Some(x) => x, None => 0 } }
```

    Assumed about the caller:
      or_zero: o_0 is 0 or 1; what is passed for o is of type Option<u64> (not tested: nothing says which values belong to an argument of this type)

It is passed as a `Bool` and a word, and for `None` the word is 0 (`Kept` in `crates/elab-v2-arena/src/tactics/read/choice.rs`). C can pass a `Bool` that says `None` with another word, and that is the value of no `Option`. Whether it matters depends on the code: this one
never looks at the word then.

**Two ways:** test that the unused words are 0, or let `put` give any words there, so that every caller is right. The second needs no test, and C programs don't have to know about it. But then `put` is a relation and no function (`Passing` in `lib/native/native.hthr`).
A proof inside of a constructor, as in `Option<Digit>`, needs a test in both cases, for that constructor only: `Reader::built` in `crates/elab-v2-arena/src/tactics/read/guard.rs` stops at such a type.

`heather run` can't call such a function at all, with the same reason.

**Done when** `or_zero` has nothing listed about `o` but that `o_0` is 0 or 1, and `heather run` can call it.
