---
title: owned fn: packed records and enums, after the first slice (mixed widths, jump tables, reach)
status: open
labels: [ownership,native,bytes-level,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-05
updated: 2026-12-15
---

What issues/owned-packed-records-and-enums-in-buffers.md left after its
first slice (flat enums as `u64` tags, multi-arm `match` as a chain of `==`
tests, and `List<R>` of a record of one word width packed as `R`'s words
end to end, all in `lib/lang/ownership/owned.hthr`'s reflector over the
existing word-list placement):

1. **Mixed-width records / padding (resolved 2026-12-15).** Generalized
   `placement*.hthr`'s `Layout::LSeq` to support tightly-packed `LRecord`
   elements natively alongside word elements, all zero-axiom (`--deny-axioms`):
   - `lib/lang/ownership/placement.hthr`: added `fields_size`,
     `Shape::record_fields`, and `Shape::elem_size`; generalized
     `Shape::layout`, `Kind::layout_of`, `SeqLaid`, and `scaled` (`ShiftLeft`
     for strides 1/2/4/8, `Mul` for general positive strides such as 9 or 12);
     `SElem(a)` leaves the active layout at `LRecord(fs)` so a following
     `SField(k)` adds `fields_offset(fs, k)` directly.
   - `lib/lang/ownership/placement_{laid,seam,inject,store_shape,fresh,walk,body}.hthr`
     & `place_complete.hthr`: generalized `Dyn::encode_elem`, `ElemRec`,
     `elem_located`, `put_through_elem_rec`, `elem_step`, `scaled_mul_runs`,
     and `pc_elem_walk_not_seq` so `placement_sound.hthr` and
     `place_complete.hthr` verify end-to-end with zero axioms.
   - `lib/lang/ownership/owned_spec.hthr`, `spec_auto.hthr`, & `owned.hthr`:
     extended `Carrier` / `spec_struct` / `spec_laid` / `spec_auto` for
     `DList(SNamed(r))`; added `RecSeq` reflection (`nth(i).unwrap_or(d)`,
     `xs[i]`, `xs[i].field`, `xs[i] := r`, `xs[i].field := v`,
     `xs.update(i, λ r => ...)`, `for t in xs`, polymorphic `List<Pair<u8, T>>`,
     and `::abi` signed/niche element field tags) while preserving uniform-width
     `packed_rec` lists (`List<Tok>`).
   - `crates/cli/src/{owned_image,owned,linked}.rs`: extended `Layout::Seq` to
     `Seq(SeqElem)` (`Word(u8)` | `Record(Vec<u8>)`), `oc_code` tag `4`,
     `format_abi_line` (`&[{u32, i64}]` / `&mut [{u32, i64}]`), and
     `linked::owned_rs` (`#[repr(C)]` when naturally aligned with zero trailing
     padding, `#[repr(C, packed)]` otherwise, generating `&[sym_param_elem]` /
     `&mut [sym_param_elem]` safe Rust slice wrappers).
   - Covered by zero-axiom tests in
     `lib/_tests/lang/ownership/owned_mixed_record_list_tests.hthr` (`MixTok`,
     `PairU8U64`, `PairU32I64`, `Mix8`, `PairU32U32`, `PolyTagged<T>`,
     `placed`, `lowers`, `bytes_level::run`, `meaning`, `spec_laid`, `SpecTotal`,
     and live `heather compile-owned --run` ELF execution) plus `heather-cli`
     unit tests.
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
