---
title: Declare how a record lies in memory, as data that the compiler can read
status: open
labels: [native, layout, design, lost-in-cutover]
area: heather-in-heather
created: 2026-11-12
updated: 2026-12-24
milestone: [nc-ownership]
---

A file header or a network packet has its fields at fixed places, in a fixed byte
order. One wants to write that down once, and get reading, writing and their laws.
The old toolchain had a declaration for it:

```heather
laid record Header { magic: u32, flags: u16, len: u16 }
```

Today that says "expected declaration after generator, found `record`". The library still has the parts
(`lib/std/sys/machine/laid.hthr`, `stored.hthr`, `layout.hthr`): one
builds the list of fields by hand from functions, gives the conversion to and from the
record, and proves that they undo each other.

By hand it is short, since each proof is `Refl()` (checked 2026-12-24, with the size 8 and the place 6 of `len`):

```heather
struct Header { magic: u32, flags: u16, len: u16 }
fn header() → LaidFields<Header, LaidIndex<LaidIndex<Unit>>> {
    laid(AsWritten, laid_extend(laid_extend(laid_first(Stored::u32_le()), Stored::u16_le()), Stored::u16_le()),
        λ f => Header::mk(f.fst.fst, f.fst.snd, f.snd), λ h => Pair::mk(Pair::mk(h.magic, h.flags), h.len), λ r => Refl(), λ f => Refl())
}
```

An array whose length is a parameter works too (`Stored::array(Stored::u64_le(), n)`). So what is missing is the
declaration that writes this. **`laid struct Header { … }` is accepted and does nothing** ([[forms-that-are-read-and-ignored]]).
The old one was used for 43 records, 40 of them in tests. The others were an arena, a map and the state of the compiled SHA-256. It also took a byte order for the record (`endian := BigEndian`), a codec for each field, and records inside records.

## What should happen

A layout is **data**, and everything else is computed from it:

```heather
inductive Shape { Byte, Word(bytes: Nat, order: Endian), Array(of: Shape, n: Nat),
                  Then(a, b: Shape), Padded(of: Shape), Aligned(of: Shape, log: Nat) }
```

A declaration gives the shape of a record, its size, a place for each field and the laws:
reading gives what was written, and different fields are apart. The compiler reads the
same data to choose loads and stores, and so nothing has to recognise a function by its name.

What Minus decided:

- The written order isn't the rule. The declaration may choose (`AnyOrder`), and one says
  `AsWritten` for C's order. The first rule is by descending alignment (2026-11-12).
- A layout can also be computed at run time, like Rust's `Layout`, with proofs (2026-11-12).
- Records with parameters: `laid record Limbs(n: u64) { w: [u64; n.toNat()] }`. The array of
  unknown size stands last, the parameter counts elements, and little-endian is the default (2026-11-24).
- Minus asked why these aren't classes. "The layout of this type" and "the compiled access for
  this layout" both can be; two layouts of one type are told apart by their term.

## Done when

`Header` above is declared in one line, its size is 8 by `Refl()`, a compiled function reads
`len` from 8 bytes with one load, and reordering the fields of a record that says `AnyOrder`
changes no proof.

## What it assumes from elsewhere

- **[[owned-packed-records-followups]]** owns records in the reader.
- **[[datarepr-separation]]** owns representations that aren't a plain sequence of fields.

Earlier thoughts: `docs/native/layout-design.md`, and Isomer (arXiv:2611.19113).
The old declaration is `git show legacy-final-2026-12:lib/std/machine/laid.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/layout-first-order-description.md`.

## From merged issues

- [[laid-field-order-chosen]]: The rule needs the alignment of each field as a number when the record is declared. If one isn't known, the written order stays.
- [[laid-publishes-copy]]: The declaration should also give the copy of a record (its bytes read back), and let a record keep its own.
- [[layout-classes]]: What stopped a class `Lay<T>` before: an instance was found by the head of the type, so `BitVec(8)` and `BitVec(32)` couldn't have one each. K1's class `LaidCodec` has one for each width.
