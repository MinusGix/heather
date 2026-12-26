# Bit widths, machine words, and `ByWidth`

Heather programs and proofs talk about integer sizes for five distinct reasons. Mixing them
together is what produces both 3×/4× copy-paste (`fixed_take_8`/`16`/`32`, `parts_8`/`16`/`32`)
and overly narrow theorems (splitting a general `BitVec(n)` identity into four `Width` cases).

This note defines the five layers and the general-purpose module
[std::data::bitvec::width](../../lib/std/data/bitvec/width.hthr) that keeps them cleanly
separated.

---

## The five layers

| Layer | Type / concept | When it belongs here | Examples |
| --- | --- | --- | --- |
| **0. Width-free** | `ℕ`, bounded naturals (`Index(xs)`, `Fin(n)`, `k < bound`), `N: Natural` | Bit width is irrelevant to the specification or algorithm | List lengths, abstract indices, math, complexity bounds ([numbers-in-words.md](numbers-in-words.md)) |
| **1. Arbitrary bit count** | `BitVec(n)` (`n: ℕ`, often `1 <= n <= word_bits`) | Exact modular/bitwise width `n` matters (`u7`, `u12`, `u24`, `u53`), independent of hardware register sizes | Bit-level algebraic/bitwise laws, packed fields, N-bit user integers |
| **2. Hardware standard widths** | `Width` (`w8 \| w16 \| w32 \| w64`) & `ByWidth<F>` | Hardware instructions, byte-aligned loads/stores, SIMD lanes, and packed memory layouts only exist at power-of-two byte sizes (`1, 2, 4, 8` bytes) | ISA encodings, SIMD lane widths, packed heap routines |
| **3. Platform / execution-mode word** | `WordMode` (`x16 \| x32 \| x64`), `Word(mode) := BitVec(mode.word.bits())` | Native pointer, register, stack slot, or heap word size of the target mode | Addresses, `usize`, `Space` heap words, OS boot mode transitions (16 → 32 → 64-bit) |
| **4. Fixed 64-bit** | `u64` (`BitVec(64)`) | Genuinely 64-bit regardless of target architecture | SHA-512, IEEE binary64 bits, ELF64 headers, Linux x86-64 ABI registers, 64-bit hash mixers |

---

## How the layers connect

### 1. Lowering arbitrary `BitVec(n)` to hardware `Width`

For any bit width `n <= 64` (or `n <= mode.word.bits()`), `Width::container(n)` chooses the
smallest hardware width that holds `n` bits:

- `n = 0` — zero-sized (erased)
- `1 <= n <= 8` → `w8` (waste `8 - n` high bits)
- `9 <= n <= 16` → `w16` (waste `16 - n` high bits)
- `17 <= n <= 32` → `w32` (waste `32 - n` high bits)
- `33 <= n <= 64` → `w64` (waste `64 - n` high bits)
- `n > mode.word.bits()` — multi-limb `Array<Word(mode), ceil(n / mode.word.bits())>` (see [field-arithmetic-design.md](field-arithmetic-design.md))

A compiled `BitVec(n)` value is represented by a `BitVec(container(n).bits())` carrying a
refinement invariant on its top `waste(n) = container(n).bits() - n` bits:

- **Zero-extended (canonical unsigned):** `raw = x.resize(container(n).bits())` (top `waste` bits are `0`), so unsigned comparisons, right shifts, and equality work directly on `raw`, while arithmetic (`+`, `-`, `*`) masks back with `resize(n)` or defers masking until observed.
- **Sign-extended (canonical signed):** `raw = x.sresize(container(n).bits())`, so signed comparisons and arithmetic right shifts work directly on `raw`.

This lets N-bit integers compile to the closest efficient hardware width with one generic
refinement theorem over `Width`, rather than a special case per bit count.

### 2. Hardware tables: `ByWidth<F>` and `WidthMap<A>`

When a compiler table, ISA descriptor, or proof certificate genuinely has one entry per
hardware width, use a 4-field record indexed by `Width`:

```heather
struct ByWidth<F: Width → Sort> {
    w8: F(Width::w8),
    w16: F(Width::w16),
    w32: F(Width::w32),
    w64: F(Width::w64),
}
```

(with `WidthMap<A> := ByWidth(λ _ => A)` for non-dependent tables).

Why a record rather than a bare function `Width → F(w)` or a 3-field `{ use8, use16, use32 }` struct:

- **Definitional projection:** `t.at(Width::w16)` reduces to `t.w16` by `Refl()`.
- **Structural equality & inspection:** no funext needed, and `t.to_list()` / `t.map(g)` / `t.zip(u)` / `t.all(P)` fold uniformly across `[w8, w16, w32, w64]`.
- **Uniform construction:** `ByWidth::of(f)` lifts any uniform `f: (w: Width) → F(w)` into a table in one call.
- **No ad-hoc 3-field subsets:** whether a width is used (`Uses`) is a `WidthMap<Bool>` (or `Width::sub(mode)` filtered by `uses.at(w)`), rather than hardcoding `{ use8, use16, use32 }`.

Use `ByWidth` **only** for hardware-width-indexed tables and certificates. Pure bitwise or
arithmetic laws should stay quantified over `n: ℕ` (Layer 1) whenever possible.

### 3. Platform word size and execution-mode transitions: `WordMode`

```heather
struct WordMode {
    word: Width,   // w16 (x86 real mode), w32 (x86 / ARM32), w64 (x86-64 / ARM64)
}
```

- `mode.word_bits()` is `mode.word.bits()` (`16`, `32`, or `64`); `mode.Word()` is `BitVec(mode.word.bits())`.
- **Sub-word packed widths are mode-relative:** `mode.packed_widths()` is `[w ∈ Width::all | w < mode.word]`:
  - `WordMode::x64` → `[w8, w16, w32]` (8, 4, 2 items per 64-bit word)
  - `WordMode::x32` → `[w8, w16]` (4, 2 items per 32-bit word)
  - `WordMode::x16` → `[w8]` (2 bytes per 16-bit word)
- Specialized to `WordMode::x64`, `WordMode::x64.Word()` reduces definitionally to `u64` with
  zero overhead for x86-64 userland proofs.
- Because `WordMode` is an ordinary value rather than an ambient global, OS boot transitions
  (16-bit real mode → 32-bit protected mode → 64-bit long mode) can be typed directly as
  transitions between code verified at `WordMode::x16`, `WordMode::x32`, and `WordMode::x64`.

---

## Migration direction for `lib/native/`

1. Keep `std::data::bitvec::width` as the single source of truth for `Width`, `ByWidth`, `WidthMap`, `WordMode`, and `Width::container`.
2. In `lib/native/owning/` (`fixed_code`, `growing_code`, `program_in_memory`), replace the 3× copy-pasted `{ use8, use16, use32 }` / `parts_{8,16,32}` / `Has_items_{8,16,32}` / `Fixed_linked_{8,16,32}` families with `ByWidth` / `WordMode::x64.packed_widths()`.
3. Keep concrete compiled entry points (`fixed_take_8`/`16`/`32`, etc.) only where `by read` requires fixed machine-width code, storing them in a `ByWidth` table for proofs.
4. Keep general bit-vector theorems at Layer 1 (`BitVec(n)`) whenever the proof does not depend on hardware width.

