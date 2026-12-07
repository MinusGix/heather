# Unified Storage Representations and `datarepr` Retirement

Status: **design settled 2026-12-06** (Minus & architecture review); **Stages 1 and 2 landed 2026-12-07** (§3).
Supersedes the automatic structural-recursion transfer half of [`docs/native/datarepr-design.md`](datarepr-design.md) and extends [`docs/native/layout-design.md`](layout-design.md) into `owned fn`.

---

## 1. Decision Summary

An audit of the live `datarepr` implementation ([`crates/elab/src/datarepr.rs`](../../crates/elab/src/datarepr.rs), 2,793 LOC; [`crates/elab/src/reprgen.rs`](../../crates/elab/src/reprgen.rs), 1,520 LOC) shows it conflates two separable jobs:

1. **Job 1 — Machine Storage Representation ("how does type `T` sit in words or bytes?"):**
   - **Live stdlib customer:** [`lib/std/bitvec/sint.hthr`](../../lib/std/bitvec/sint.hthr) (`datarepr I8..I64 for SInt(8..64) { R := BitVec(w), abs := BitVec::as_signed, ... }`), queried via `repr_of(ty)` in `runtime.hthr` so `SInt(64)` passes in one 64-bit register word.
   - **Missing today:** `owned fn` (`lib/lang/ownership/shape.hthr`) does not read `datarepr` at all, and there is no general user-facing way to define custom/arcane packing (bit-fields packed into one `u64`, zero-cost newtypes like `NodeId(u32)`, tagged pointers, niche-optimized `Option`/`When`, SwissTable control words) that works uniformly across `owned fn`, `laid record`, and native arrays.
   - **Decision:** **KEEP & UNIFY** with Heather's existing [`Layout` / `Stored<A>` / `laid record`](layout-design.md) system via a small pure-Heather typed registry (`register def ...`), removing all Rust source-text emission.

2. **Job 2 — Automatic Structural-Recursion Function Transfer (`reprgen.rs` + `Repr_N` / `Impl` generator):**
   - Generates per-inductive `Repr_N` records with constructor images + `fold_law`, then rewrites single-parameter structurally recursive spec functions (`List<Tok>` → carrier `R`) by emitting surface source strings and closing inductions with explicit `j` motives.
   - **Live stdlib customers:** Effectively **zero** outside its own tests.
   - **Why it is superseded:**
     - Real high-performance algorithms (Sparse Sets, SwissTables, Eytzinger, Union-Find, `memchr`, `crc32`, lexers) are imperative loops, random-access indexing, and bit-tricks (`owned fn`), not structural folds over `List`.
     - Generic algorithm reuse ("write once over an abstract list/map, instantiate on `Vec`/`SwarTable` with bounds") is served far more transparently and generally by **composable API typeclasses** ([`docs/library/data-structures-api-design.md`](../library/data-structures-api-design.md)) without opaque codegen or single-parameter fold restrictions.
     - The genuine core insight of `datarepr`—**certified refinement `(R, abs : R → S, inv : R → Type)`**—is a 5-line ordinary Heather class/record (`Refines<R, S>`), not 4,300 LOC of Rust text-emission.
   - **Decision:** **RETIRE** `reprgen.rs` and the transfer/text-emitting machinery of `datarepr.rs` once `SInt(8..64)` migrates onto the unified storage representation below.

---

## 2. The Unified Two-Tier Storage Model

Heather already has a proved byte-layout library in [`lib/std/machine/`](../../lib/std/machine/):
- **Layer 1 ([`layout.hthr`](../../lib/std/machine/layout.hthr)):** `Layout(size, align_log)`, field tables, `Layout::Fits`.
- **Layer 2–3 ([`stored.hthr`](../../lib/std/machine/stored.hthr), [`part.hthr`](../../lib/std/machine/part.hthr)):** `Stored<A>` (`layout`, `read: List<u8> → A`, `write: A → List<u8>`, `sized`, `round`) and field lenses `Part<A, B>`.
- **Layer 4 ([`laid.hthr`](../../lib/std/machine/laid.hthr)):** `laid record T { ... }` automatically generates `T::stored()` and `T::f_part()` with `AnyOrder` or `AsWritten` (`repr(C)`) layout, and already allows per-field custom `codecs := [...]`.

What is missing is (a) a **bit/word-level representation tier** below byte codecs, and (b) wiring both tiers directly into **`owned fn`'s `Shape` / `placement`** via Heather's typed registry (`registered(...)`), so normal structs continue generating layout automatically while custom/arcane representations plug in seamlessly.

### 2.1 Tier A — Register / Bit-Packed Representation (`WordRepr`)

For any type `T` stored inside a single machine word (`w ∈ {8, 16, 32, 64}` bits, or general `BitVec(w)`):

```heather
// Total / surjective word repr (e.g. SInt(64), newtype NodeId(u32), packed bitfields):
record WordRepr<T>(w: Nat) {
    to_bits   : T → BitVec(w),
    from_bits : BitVec(w) → T,
    roundtrip : (x: T) → from_bits(to_bits(x)) = x,
}

// Refinement / niche-carrying word repr (non-surjective carrier with invariant):
// Covers Bool, flat enums, Fin(n), NonZeroU64, tagged pointers, niche-packed Option/When!
record PackedRepr<T>(w: Nat) {
    inv       : BitVec(w) → Type,
    abs       : (b: BitVec(w)) → (ok: ∥inv(b)∥) → T,
    encode    : T → BitVec(w),
    encode_ok : (x: T) → inv(encode(x)),
    roundtrip : (x: T) → abs(encode(x), encode_ok(x)) = x,
}
```

Every `WordRepr<T>(w)` trivially embeds into `PackedRepr<T>(w)` (with `inv := λ _ => True`).

**Immediate wins of Tier A:**
1. **`SInt(8..64)` becomes 4 lines of pure Heather:**
   ```heather
   register def i64_repr: WordRepr<SInt(64)>(64) =
       WordRepr(λ x => x.bits, BitVec::as_signed, SInt::as_signed_bits);
   ```
2. **Automatic `Stored<T>` derivation:** A single generic combinator `Stored::of_word_repr(r: WordRepr<T>(8 * k), endian)` derives `Stored<T>` from `Stored::le_bytes(k)` / `Stored::be_bytes(k)`—so `SInt(64)`, newtypes, and bit-packed headers work as ordinary fields inside `laid record` for free!
3. **Arcane bit-packing with zero trust:** A struct like `record EntryHeader { tag: u8, flags: u8, len: u16, hash: u32 }` or a 64-bit tagged pointer can define a custom `WordRepr<EntryHeader>(64)` using shifts/masks (`BitVec` operations), prove `roundtrip` (typically 1 line via `bv_decide`!), and register it. Both `owned fn` and `laid record` store it in a single 64-bit register/slot, and field reads/writes compile directly to shifts/masks verified against `roundtrip`!
4. **Niche optimization (`Option`/`When`):** Because `PackedRepr<T>(w)` carries `inv : BitVec(w) → Type`, any unused bit pattern (`∃ niche: BitVec(w), ¬inv(niche)`) automatically yields a zero-overhead `PackedRepr<Option<T>>(w)` and `PackedRepr<When<T, P>>(w)` (e.g. `Option<NonZeroU64>` in 8 bytes, `When<Idx, P>` with sentinel `0xFFFF_FFFF` in 4 bytes).

### 2.2 Tier B — Multi-Word / Custom Byte Layout (`Stored<T>` + `laid record`)

- **Default case (zero boilerplate):** Ordinary records in `owned fn` and `laid record` continue generating their default field layout automatically (fields placed via `Layout::in_order` / `AnyOrder`, packed arrays `List<T>` striding by `layout.stride()`).
- **Custom byte layout ("arcane packing"):** Users override the default by providing a custom `Stored<T>` (or `laid(codecs := [...], order := AsWritten)` / custom `Field` table checked by `Layout::fits_of_bit`) and registering it via `register def ... : StorageReprEntry`.
- **Uniform principle (inherited intact from `datarepr`):** Nothing is trusted—every custom representation carries its kernel-checked roundtrip/refinement proof (`round` / `roundtrip`), and the compiler lowers reads/writes through that proved codec. There is never an unrestricted `implemented_by`.

### 2.3 Integration with `owned fn` (`Shape` / `placement`) and `runtime fn`

- **`owned fn` ([`lib/lang/ownership/shape.hthr`](../../lib/lang/ownership/shape.hthr), `owned.hthr`):**
  - When reflecting a type `T` into `Shape`, check `registered(WordReprEntry)` / `registered(PackedReprEntry)` before falling back to automatic record/enum packing.
  - A type with a `WordRepr<T>(w)` lowers to `SWord(WBits(w))` at the `bytes_level` boundary (passing in a register and packing tightly in `List<T>`), with `to_bits`/`from_bits` witnessed in `owned_spec`'s value-level bridge—zero changes to `bytes_level` or x86 lowering!
  - Multi-word custom `Stored<T>` plugs into `placement`'s byte-heap slot encoding (`LStruct` / `LSeq`).
- **`runtime fn` (`lib/native/runtime/runtime.hthr`):**
  - Replace the single `repr_of(ty)` (`Request::Repr`) lookup with reading `registered(WordReprEntry)` (or drop it entirely once `runtime fn` completes its convergence onto `bytes_level` / `owned fn`).

---

## 3. Staged Migration & Retirement Plan

1. **Stage 1 — Library types & registry (`lib/std/machine/word_repr.hthr`):** **landed 2026-12-07.**
   - As built: `WordRepr`, `PackedRepr` (with `to_packed`, `decode`/`to_word` given a decision of `inv` and a fallback, and `option_niche`), byte codecs `Stored::of_word_repr_le/_be` and the aligned `Stored::of_u{8,16,32,64}_repr*`, with their `get`/`put`/`Exact` lemmas. `SInt::word_repr(n)` and `SInt::i{8,16,32,64}_repr()` are registered in `sint.hthr` beside the `datarepr` lines, which stay until Stage 2. Probes, all zero-axiom: [`lib/_tests/std/machine/word_repr_tests.hthr`](../../lib/_tests/std/machine/word_repr_tests.hthr) (`i64`/`i32` fields of a `laid record`; `EntryHeader` packed into a `u64` with its round trip and exactness by `bv_decide`; `NonZero` and `Option<NonZero>` in eight bytes, `None` at zero).
   - **Registry entries are names, not typed values.** `WordReprEntry { carrier, width, repr: String }` (and `PackedReprEntry`), made by `WordReprEntry::of(r, name_of(Head), name_of(repr))`, which asks for the representation so an entry is made only where one of its width exists. An entry holding `carrier: Type` and the representation would live in `Type<1>`, and universes are non-cumulative, so a tactic could not `map` or `filter` a list of them. Stage 2's reader filters by `carrier` (`WordReprEntry::of_carrier`), looks `repr` up, and reads the type and width off its type `WordRepr<T>(w)`.
   - `laid record` fix found on the way: a field whose type is applied to a closed type (`Option<NonZero>`) was refused as "size depends on the parameters"; `laid_any_open` now treats a global applied to closed arguments as closed.
   - Original plan:
   - Define `WordRepr<T>(w)`, `PackedRepr<T>(w)`, `Stored::of_word_repr`, and the typed registry record `WordReprEntry`.
   - Register `WordRepr` instances for `SInt(8)`, `SInt(16)`, `SInt(32)`, `SInt(64)` in `lib/std/bitvec/sint.hthr`, and verify `laid record` embedding `SInt(64)` + a sample bit-packed struct proved via `bv_decide`.
2. **Stage 2 — Wire `WordRepr` into `owned fn` (and `runtime fn` if still active):** **landed 2026-12-07.**
   - **Finding an entry** (`lib/std/machine/word_repr_find.hthr`, shared by both generators): of `registered(WordReprEntry)` read where the program is written (a generator's `reprs`/`words := registered(WordReprEntry)` default), the entries whose `carrier` looks up to the type's head global, then the first whose representation's type `WordRepr<T>(w)` has `T` defeq to the type (`SInt(64)`, not `SInt(32)`). Names are compared by the global they look up, since a viewed global carries its display name and an entry its qualified one.
   - **`owned fn`** (`owned.hthr`): such a type interns as `SWord(WBits(w))`, as a parameter, a result and a `List<T>` element, so nothing below the reflector (`placement`, `bytes_level`, x86 lowering) changes. A field read is that field of `from_bits` of the word (or the part a constructor was built from, when it is in scope); a constructor is `to_bits` of the record; a callee of the carrier's namespace (`SInt::add`), or one whose declared result is the carrier, is read through its definition. An order comparison of such values is refused (the word's unsigned order is not the type's); equality is the words'. The prefix publishes `f::word_repr_i: WordRepr::RoundTrips(r)` per representation the signature names, proved by the representation's own `roundtrip` (`WordRepr::word`/`value`/`round_trips` in `word_repr.hthr`), the value-level bridge from the IR's words to the source's values. Probes, zero-axiom: [`lib/_tests/lang/ownership/owned_word_repr_tests.hthr`](../../lib/_tests/lang/ownership/owned_word_repr_tests.hthr) — `SInt(64)` arithmetic and conversions, `List<SInt(64)>` read and `&mut` write, and `Hdr { tag: u8, flags: u8, len: u16, hash: u32 }` packed into a `u64` by shifts (round trip by `bv_decide`) as parameter, result, `List` element, field read and rebuild; `compile-owned` certifies x86-64 ELFs for `i64_add` and `hdr_with_len` (placed, lowered, `StartRuns`, `LowerProgramSpends`, `EndToEnd` kernel-checked).
   - **`runtime fn`** (`rt_reflect.hthr`, `runtime.hthr`): `Known.words` replaces `Request::Repr`/`repr_of` in `repr_ty`, `is_repr_typed` and `ty_within`. A `ReprEntry`'s `abs`/`emb` are `WordRepr::value`/`WordRepr::word` at the representation, and its own operations are the carrier's namespace plus the global `from_bits` applies (`BitVec::as_signed`). `RecInfo::word_repr` states each round trip by `refl`, so `rt_repr_entry` checks both directions definitionally and refuses a representation that comes back only by its proof (a packed record: `owned fn` holds those). Probes, zero-axiom: the existing `runtime_sint_tests`/`runtime_sint_loops_tests` unchanged, and [`lib/_tests/native/runtime/runtime_word_repr_tests.hthr`](../../lib/_tests/native/runtime/runtime_word_repr_tests.hthr) (a `Meters` newtype with no `datarepr`, `SInt(64)`, the packed refusal). `runtime fn` no longer depends on `datarepr I8…I64` or `Request::Repr`; those, now unused by either generator, are Stage 3's to delete.
   - Original plan: teach `owned.hthr` to look up `registered(WordReprEntry)` when assigning `Shape` and emitting value bridges; migrate `runtime.hthr`'s `SInt(64)` handling off `Request::Repr` onto `registered(WordReprEntry)`.
3. **Stage 3 — Retire `datarepr` Job 2 cleanly:**
   - Remove `datarepr` syntax & elaboration (`crates/elab/src/datarepr.rs`, `crates/elab/src/reprgen.rs`, `Request::Repr` in `tactic.hthr` / `host.rs`, and the `datarepr` lines in `sint.hthr`).
   - Archive `docs/native/datarepr-design.md` to `docs/archive/` if historical pointers remain, or delete per [`docs/README.md`](../README.md).
   - Net deletion: ~4,300 LOC of Rust source-text codegen replaced by ~150 LOC of pure Heather + existing `registered(...)` machinery.
4. **Stage 4 — Arcane multi-word & niche layouts:**
   - Wire `PackedRepr<T>(w)` (niche-carrying word types, `Option`/`When` niche packing) and custom `Stored<T>` overrides into `owned fn` as concrete data structures (e.g. SwissTable control/bucket blocks, tagged pointers) demand them.
