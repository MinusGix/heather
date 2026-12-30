---
title: A C function that Heather calls is an axiom
status: closed
labels: [k1,native,language]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-30
---

Heather can't call a C function yet. When it can, the declaration has to say what the function does, and nothing proves that. Minus, 2026-12-24: "effectively any C function is an axiom that you get sanity from it and should be considered as such."

So this is an axiom, and is treated like one:

```heather
extern fn write(fd: u32, bytes: List<u8>) → Written    // how it is written isn't decided
```

- `heather check` lists it: `axioms: write`.
- `--deny-axioms` refuses it, and every proof that rests on it.
- `heather build` lists it for each exported function that calls it, in the output and in the header. Today it refuses any file with an axiom. That has to become: refuse axioms, except for these, which are named.
- Two different things are assumed: what the function returns, and that it keeps to the convention, returns, and changes only the memory that it was lent. The list should have both.

What can be tested when it returns should be, as with the preconditions of a function that C calls ([section 12 of the design](../docs/native/compiler-design.md#who-makes-sure-of-a-precondition)).
The meaning of such calls belongs to [programs and the outside world](../docs/language/outside-world-design.md). A proof about the C function's machine code would replace the axiom: [[foreign-code-checked-properties]].

**Done when** a Heather function calls one C function, `heather check` lists it as an axiom, and `--deny-axioms` refuses it by name.

## Resolution (2026-12-30)

Implemented end-to-end across syntax, elaboration, module receipts, `by read`, codegen, runtime wrapper stubs, assumption surfacing, and `&mut List<uN>` in-place buffers:

1. **Surface syntax & axiom gating:** `extern C fn name [as "c_sym"](...) → R;` (non-stringly-typed ABI `C`, optional explicit ELF symbol name; unknown ABIs and stringly-typed `extern "C" fn` are refused). Elaborates to a kernel `Decl::Axiom` (or for `&mut List<uN>` parameters, a single `Sigma` axiom projecting the function `Def` and a `<name>_len` length-preservation theorem), persisted in `.k1t` receipts (`Declared::extern_fns`). Refused by default in `heather check`, `heather wire`, and `heather replay` (requiring `--allow-axioms`, which still lists every `extern C fn` axiom by name), and refused in standalone executables and `heather run`.
2. **IR oracle & automatic C linking (`heather build`):** Added `Native::Foreign`, `NativeCodeOn`, `GuardCodeOn`, `HasForeign`, and the `"extern_c"` registry table; `by read` lowers `extern C fn` calls automatically (pure scalars `u8`/`u16`/`u32`/`u64`/`Bool`, read-only and `&mut List<uN>`, `Unit`, plain structs, and up-to-2-word structs/enums) and emits `SHN_UNDEF` + `R_X86_64_PLT32` relocations. Mixed builds combining `extern C fn` and `--extern` Heather callees work together seamlessly.
3. **Post-call runtime return checks & `&mut List<uN>` buffers:** Added verified local `.text` wrapper stubs (`lib/native/object/foreign_stub.hthr` + `ExportedWithExternsOnW` in `lib/native/object/compose.hthr`). After calling C, stubs normalize and check `Bool` returns (`< 2`), check multi-way enum discriminants (`< ways.len()`), run synthesized `GuardCode` routines for decidable return refinements (struct and enum payloads) — trapping immediately with `ud2` (`SIGILL`) when C violates an invariant — and preserve `&mut List<uN>` `(ptr, len)` registers across C calls while callers automatically emit `separate` anti-aliasing guards.
4. **Full assumption surfacing (and privacy preservation):** Every imported C symbol, post-call check, and assumption (SysV AMD64 ABI, termination, memory preservation outside `&mut` buffers, in-place length preservation for `&mut List<uN>`, axiom fidelity, and any untested return invariants) is surfaced in CLI stdout (fresh and cached), C99 `.h` comments (`emit_header_with_foreigns`, no colliding `extern` prototypes), Rust Edition 2024 bindings (`emit_rust_with_foreigns`, forcing `pub unsafe fn` + `/// # Safety`), `--contract` (`render_object_contract_ext` with accurate `.text` bytes and `PC32`/`PLT32` counts), `.note.heather` (`object_note_payload_ext`), and `proof.hthr` (`heather check --allow-axioms`). `priv extern C fn` Heather names are sanitized across all emitted artifacts while retaining the ELF symbol and type signature.

### Evidence

- `crates/k1-cli/tests/extern_c.rs`: 8 end-to-end tests covering syntax/formatting/refusals, `check`/`wire`/`replay` axiom gating, pure & read-only C linking, mixed `extern C fn` + `--extern` Heather linking, 11 adversarial lying-C `SIGILL` traps, assumption surfacing across all 6 artifact channels (including C99 and Rust Edition 2024 drivers), and `&mut List<uN>` in-place buffers (1 and 2 `&mut` buffers, struct/ro-buffer prefix, `_len` theorems, `separate` aliasing `SIGILL`, lying-C `Bool` `SIGILL`, and `ExportedWithExternsOnW` proof checking).
- Regression suites passed: `multi_object`, `rust_bindings`, `contracts`, `objects`, `front_door`, `library elf_format_in_the_small_kernel`, and `scripts/test --lints`.

### Remaining future work

- Nested structs containing `&mut List<uN>` fields, C function-pointer callbacks, and non-x86-64 codegen backends.
- Replacing `extern C fn` axioms with verified properties of foreign machine code ([[foreign-code-checked-properties]]).

