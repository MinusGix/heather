---
title: owned fn: packed records and enums, after the first slice (mixed widths, jump tables, reach)
status: open
labels: [ownership,native,bytes-level,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-14
---

What issues/owned-packed-records-and-enums-in-buffers.md left after its
first slice (flat enums as `u64` tags, multi-arm `match` as a chain of `==`
tests, and `List<R>` of a record of one word width packed as `R`'s words
end to end, all in `lib/lang/ownership/owned.hthr`'s reflector over the
existing word-list placement):

1. **Mixed-width records / padding (deferred — blueprint below).** A record
   whose fields are words of different widths (`{ kind: u8, start: u32,
   end: u32 }` or `PolyPairSlot<u8, u64>`) is not packed: the reflector
   packing uses a `List` of one word width, so its fields must share a
   width. Doing it natively requires generalizing `placement*.hthr`'s
   `Layout::LSeq` (21k lines across 20 proof modules) to carry record
   elements with non-word stride:
   - `lib/lang/ownership/placement.hthr`:
     - Replace `LSeq(el, size, shift)` with `LSeq(el, stride, shift_opt)`
       (or `LSeq(el, elem_layout, stride, shift_opt)` where `elem_layout`
       is either a word width `W(size, shift)` or a tightly packed record
       `R(field_sizes, stride)` with `stride = sum(field_sizes)`).
     - Generalize `Shape::layout` for `DList(el)` to emit `LSeq` when
       `el.word_size()` is `Some(s)` OR `Shape::layout(el) = LRecord(fs)`
       (with `stride = fields_offset(fs, fs.len())`).
     - In `place_step` for `SElem(a)`: scale `a` by `BShl(shift)` when
       `stride` is a power of two and by `BMul(stride)` otherwise; preserve
       the resulting `Layout::LRecord(fs)` so a subsequent `SField(k)` adds
       `fields_offset(fs, k)` directly (the walk already composes
       `place_step` left-to-right).
     - Keep `Read`/`Write` of whole record elements rejected (must step
       into `SField(k)`), or emit per-field loads/stores in `owned.hthr`
       when reading/writing whole `R` values.
   - `lib/lang/ownership/placement_laid.hthr` & `placement_seam.hthr`:
     - Generalize `SeqLaid(tys, strs, k, el, stride)` to take an element
       decoder/encoder (`ElemLaid`: word bytes OR record-field bytes via
       `RecLaid`) instead of assuming `el.word_size() = Some(size)`.
     - Update `Dyn::encode_elems` / `Dyn::decode_elems` and
       `SeqLaid::nth_bytes` to splice element `i` at byte offset
       `i * stride`..`(i + 1) * stride`, and prove `RecLaid` composition
       with `SeqLaid` at `i * stride + fields_offset(fs, f)`.
   - `lib/lang/ownership/placement_inject.hthr` & `placement_store{,_shape}.hthr`:
     - Update `HeapInjects` and `store_elem_preserves` / `store_field_in_elem`
       to reason over arbitrary positive `stride` (replacing `2^shift`
       power-of-two bounds with `i * stride + stride <= n * stride < 2^64`).
   - `lib/lang/ownership/placement_walk.hthr`, `placement_body{,_defs}.hthr`,
     & `placement_sound.hthr`:
     - Propagate the generalized `SElem` offset arithmetic (`mul` vs `shl`)
       and `SElem` followed by `SField` address/preservation lemmas through
       `walk_step_sound` and `body_sound`.
   - `lib/lang/ownership/owned_spec.hthr` & `owned.hthr`:
     - Extend `owned_spec::Carrier` / `spec_dflt` for `DList(SNamed(r))`
       and let `owned.hthr::intern_ty` keep mixed-width `List<R>` as a
       native `DList(SNamed(r))` instead of rejecting or repacking it.
   - `crates/cli/src/{owned_image,owned,linked}.rs`:
     - Extend `Layout::Seq` from `Seq(u8)` to `Seq(SeqElem)` (word or
       packed record fields) in `oc_code`, `owned_image::{signature,
       c_declaration,parse_arg}`, `owned::format_abi_line`, and
       `linked::{OwnedParam,OwnedSignature,owned_rs}` (generating
       `&[sym_param_elem]` / `&mut [sym_param_elem]` slices of
       `#[repr(C)]` / `#[repr(C, packed)]` structs).
2. **Jump tables.** A `match` on an enum is a chain of tests (one per arm
   not spelled as the default, `_`'s arms merged); a dense enum could
   dispatch through a table of labels once FunctionIR/bytes_level have an
   indirect branch with its proof.
3. **Packed-list reach (resolved 2026-12-14).** Extended `owned.hthr`'s
   parts-held record (`rv_parts` / `rv_record_parts` / `rv_grouped`)
   handling so fixed-width word records (`Tok`, etc.) work as:
   - lifted loop state (`let mut t: Tok` in `while`, `Loop::steps`, and
     `for` loops, including `if` reassignment via `OutGroup` joins);
   - return values of an `owned fn` (`→ Tok`, flattened into word results
     with `rd.parts` and `::abi` field tags);
   - arguments passed to another `owned fn` (callee specialized on demand
     with `flat_mask` while standalone callees retain their `&Tok`
     `LRecord` ABI);
   - `for t in toks` loops over packed `List<Tok>` (using `packed_count`
     and `packed_read`).
   Windows (`toks[a..b]`) and `List::replicate` on packed record lists
   remain refused by name (`not_packed`).
   Covered by zero-axiom tests in
   `lib/_tests/lang/ownership/owned_container_layouts_tests.hthr` and
   `lib/_tests/lang/ownership/owned_enum_packed_tests.hthr`.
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
