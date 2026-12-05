---
title: owned fn: packed records and enums, after the first slice (mixed widths, jump tables, reach)
status: open
labels: [ownership,native,bytes-level,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-05
---

What issues/owned-packed-records-and-enums-in-buffers.md left after its
first slice (flat enums as `u64` tags, multi-arm `match` as a chain of `==`
tests, and `List<R>` of a record of one word width packed as `R`'s words
end to end, all in `lib/lang/ownership/owned.hthr`'s reflector over the
existing word-list placement):

1. **Mixed-width records / padding.** A record whose fields are words of
   different widths (`{ kind: u8, start: u32, end: u32 }`) is not packed:
   the packing is a `List` of one word, so its fields must share a width.
   Doing it right is a native layout: `placement.hthr`'s `Layout::LSeq`
   with a record element (stride the record's size, padded or not), the
   walk's `SElem` scaled by a multiply instead of a shift, then `SField`'s
   offset (the walk already composes them), and `Strs::Laid`'s `SeqLaid`
   generalized past `el.word_size() = Some(size)`, with the seam's
   `Dyn::encode` and the soundness lemmas that read an element as a word.
2. **Jump tables.** A `match` on an enum is a chain of tests (one per arm
   not spelled as the default, `_`'s arms merged); a dense enum could
   dispatch through a table of labels once FunctionIR/bytes_level have an
   indirect branch with its proof.
3. **Packed-list reach.** A record held as parts (`rv_parts`) is read and
   written whole and read by field; it is not yet a lifted loop's state
   (`let mut t: Tok`), a function's result, or an argument to another
   `owned fn`; `for t in toks`, windows (`toks[a..b]`) and
   `List::replicate` of a record are refused by name (`not_packed`).
4. **Enum tests.** A `Bool` function by `match` on an enum
   (`fn is_word(k) → Bool { match k { … } }`) used as an `if`'s test is
   not reflected (`conn_of` reads two-armed matches only), and an enum has
   no `==` unless the program declares one; a `match` reads it today.
5. **Word literal patterns.** The surface has no literal patterns
   (`match b { 32 => …, _ => … }`); words are matched by `if`/`else if`
   (already a chain of tests) or turned into an enum first.
6. **Runtime cost of a non-power-of-two stride.** A packed list's record
   count is `len / stride`; for a stride of 2 or 4 it is a shift, otherwise
   each guarded access pays a `DIV` (`packed_count`). A count hoisted out of
   a loop, or a capacity carried as a parameter, would drop it.

## Related
- [[owned-packed-records-and-enums-in-buffers]]
- [[owned-ergonomics-and-magick]]
