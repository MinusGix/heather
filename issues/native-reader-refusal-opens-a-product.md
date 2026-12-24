---
title: "`read` says \"match on a number\" for a product, since `*` on ℕ computes"
status: open
labels: [native, reader, diagnostics]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

    fn f(xs: List<u8>, i: u64) → Bool { i.toNat() * len(xs) + 1 < 9 }
    fn f_native → Native(f) { by read }

used to say that a product of two numbers can be larger than every word
([two words multiplied](native-reader-product-of-two-words.md)). Now it shows the
opened `toNat` as `match i as … { BNil => 0, … }` and says "this is a match on a
number, which no word holds".

`what_has_no_code_is_refused_with_the_expression_at_fault` in
`crates/k1-cli/tests/native_read.rs` fails for it, 1 case of 30. It fails on
`claude/next` at `d639a0b75` as well. The suite passed on `489bea54f`, before
"One product on ℕ: `*` computes" (`49b7a4b51`) and the new reader came together, so
that is probably where it began. The place to look at is where
`crates/elab-v2-arena/src/tactics/read/view.rs` opens what a stuck term is about:
the product is taken apart there before `product_in` in `forms.rs` sees it.

The program is refused either way. Only the reason is worse.

**Done when** the test passes with the old reason.
