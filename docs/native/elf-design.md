# ELF object files and executables

Status: **overview of what is built, plus design for what comes next (2026-12-28).** Everything in [What we have today](#1-what-we-have-today) is checked in `lib/native` and `lib/x86` and used by `heather build` and `heather run`. Everything after that is a roadmap for correctness, missing features, unifying the two executable paths, loader portability, closing the remaining Rust trust gaps, hillclimbing against external ELF test suites, and replaying these proofs independently.

## In short

- **What works today.** Heather formalizes ELF64 for x86-64 on top of reusable `std` primitives ([`std::data::bytes`](../../lib/std/data/bytes.hthr), [`std::num::pow2`](../../lib/std/num/pow2.hthr), [`std::num::span`](../../lib/std/num/span.hthr)) and named gABI constants ([`object/constants.hthr`](../../lib/native/object/constants.hthr)) in two specification-as-reader modules: [`Elf::read`](../../lib/native/object/format.hthr) for relocatable object files (`ET_REL`, linked by `cc`/`ld`/`lld`/`mold`) and [`Elf::read_program`](../../lib/native/executable/format.hthr) for static Linux executables (`ET_EXEC`, no linker). Writers are untrusted and proved to round-trip (`object_reads`, `written_reads`, `program_reads`). Linker and OS loader behavior are explicit hypothesis records (`Elf::Linked` — with `Rights::Sound`, `sh_addralign` alignment, and pairwise section disjointness — plus `Elf::Started` and `Linux::Begins`) with non-vacuity proofs (`can_be_linked`, `can_be_started`, [`Started`](../../lib/x86/Thread/Programs/Started.hthr)). C99 `.h` header emission and System V AMD64 ABI soundness are proved inside Heather ([`object/header.hthr`](../../lib/native/object/header.hthr), `lib/native/c_abi/`). Negative/mutation test suites ([`examples/object.hthr`](../../lib/native/examples/object.hthr), [`examples/executable.hthr`](../../lib/native/examples/executable.hthr), [`examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr)) and 100% small-kernel `crates/k1` replay (`elf_format_in_the_small_kernel`) are in place. The legacy pre-K1 fixed-template byte array style (`docs/native/compiler-theorem.md@legacy-final-2026-12`, `StaticElf64Image`, and `wave4/{elf64,k0_5_elf}.hthr`) is gone.
- **Remaining §2 correctness item.** Items 1–4 and 6–9 of [§2](#2-correctness-improvements-to-the-current-formalization) are landed (`e_shoff` alignment and non-overlap, `sh_addralign` validation and `Elf::Linked` alignment, `.strtab[0] == 0`, non-empty global symbols in loaded sections, zero non-symtab `sh_link`/`sh_info`/`sh_entsize`, `e_entry` in a `May::run` segment, six zeroed `PT_GNU_STACK` fields, `Rights::Sound` + pairwise disjointness in `Elf::Linked`, named constants, and `examples/executable.hthr`). Only per-section `R`/`RX`/`RW` permissions in `Elf::Linked` remain, to be added alongside `.rodata`/`.data`/`.bss`.
- **Two missing axes of features.** *For compilation:* `.rodata`/`.data`/`.bss` separation, `SHT_RELA` relocations and `SHN_UNDEF` imports, ISA parameterization (`e_machine`, endianness, page size) for [ARM](arm-design.md) and future targets, static PIE (`ET_DYN`), `.eh_frame`/DWARF debug sections, `.a` archives, Rust bindings, and `PT_NOTE` metadata. *For comparing to and analyzing foreign code:* separating a wider general ELF64 **parser** from stricter **semantic predicates** (`Linkable`/`Startable`), so Heather can parse GCC/Clang/rustc objects and binaries without weakening soundness.
- **Unify the two executable paths.** `heather run f args…` (`lib/native/executable/` specialized harness) and `heather build`/`run main.hthr` (`Standalone`, proving the full syscall trace through `exit_group`) should converge onto `Standalone` via a synthesized `fn main` once `Standalone` supports recursion. That removes the duplicated harness proofs, retires `Elf::Started`, lifts the 6-arg / 9-result / no-heap caps, moves Rust CLI I/O into proved Heather, and makes `heather run` binaries cacheable across arguments.
- **Minimize loader assumptions.** Both `argc == 0` (`LastText::code`, `Arguments`, `Linux::Begins`) and `stack.low >= 2^46` (dropped completely via `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh` + dynamic `ClearGiven`) are now eliminated alongside closed fds 0/1/2 (`main_reserve.hthr`). Remaining loader assumptions: fixed `ET_EXEC` virtual addresses (`0x400000`, `0x1_0000_0000`), pre-mapped `stack.below`, and non-page-aligned first `PT_LOAD` rounding down over the ELF header. Each can be weakened or discharged by page-separated `PF_R` headers, stack probing / `--stack segment`, static PIE, and a printed + `PT_NOTE` System Contract.
- **Close the Rust trust gaps.** C99 `.h` header generation and ABI soundness are now inside Heather: the `compile.rs` `id + i` type-alias bug is fixed (`Elaborated::constructors_of`), `c_header.rs` is deleted, [`compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) emits `.h` files via [`Native::Header::emit_contents_header`](../../lib/native/object/header.hthr), and every object `proof.hthr` certifies `header_right`, `header_valid`, and `header_abi_sound` against Heather's formal C99/System V AMD64 ABI model ([`lib/native/c_abi/sound.hthr`](../../lib/native/c_abi/sound.hthr)). Remaining work: move `heather run` CLI I/O ([`run.rs`](../../crates/k1-cli/src/run.rs) + [`start.rs`](../../crates/k1-cli/src/run/start.rs)) into synthesized `Standalone` `main`, and add verified Rust `extern "C"` bindings.
- **Hillclimb against permissive external ELF suites.** Vendor permissively licensed fixtures (LLVM `llvm-readobj`/`lld`/`yaml2obj`, REMS `LinkSem`, `gimli-rs/object`, `goblin`, `mold`, Go `debug/elf`, `elftoolchain`, Corkami `pocs`) under `vendor/elf-tests/`. Running them fast requires compiling `Elf::read`/`Elf::read_program` natively (buffer/word-based rather than unary `ℕ`), making this a high-value dogfooding target.
- **Independent checking (`k1` and a second fast checker).** `crates/k1` now replays `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations in CI (`elf_format_in_the_small_kernel` in [`library.rs`](../../crates/k1-cli/tests/library.rs)), using the zero-distortion `same_self` / `cong_args` proof pattern and Rule-5-clean `k1` hygiene (`MAX_PENDING = 262_144`, universe-closed `Fuel::levels` short-circuit). A compiled verified Heather kernel ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)) or faster Lean checker still closes the single-fast-kernel gap for full machine-code and compiled-binary certificates.

---

## 1. What we have today

### Design principle: specification-as-reader

The current formalization replaces the pre-K1 fixed-template `StaticElf64Image` approach (where a writer stamped lengths into a hardcoded 232-byte header and theorems talked only about that template). Instead, the ELF format is defined by **partial specification parsers**:

| Role | Relocatable objects (`.o`) | Static executables | Trusted? |
| --- | --- | --- | --- |
| **Format specification** | [`Elf::read`](../../lib/native/object/format.hthr) | [`Elf::read_program`](../../lib/native/executable/format.hthr) | **Yes** — defines what a file means |
| **Untrusted writer** | [`Elf::object`](../../lib/native/object/write.hthr) | [`Elf::written_file`](../../lib/native/executable/format.hthr), `Elf::call_file`, `Native::main_file` | **No** — proved to round-trip (`object_reads`, `written_reads`, `program_reads`) |
| **Loader assumption** | [`Elf::Linked`](../../lib/native/object/linked.hthr) | [`Elf::Started`](../../lib/native/executable/started.hthr) and [`Linux::Begins`](../../lib/x86/Thread/Start.hthr) | **Yes** — explicit hypothesis in end-to-end theorems |
| **Non-vacuity proof** | `can_be_linked` ([`linked.hthr`](../../lib/native/object/linked.hthr)) | `can_be_started` ([`starts.hthr`](../../lib/native/executable/starts.hthr)), [`Started`](../../lib/x86/Thread/Programs/Started.hthr) | Proves the loader hypothesis is satisfiable |
| **Bridge to `Linux::Begins`** | — | [`Elf::Started::of`](../../lib/x86/Thread/Programs/Files.hthr) | Proves `Elf::Started` follows from `Linux::Begins` |
| **End-to-end theorem** | [`Elf::Exported`](../../lib/native/object/exported.hthr), [`HeaderAbiSound`](../../lib/native/c_abi/sound.hthr) | [`Elf::Runs`](../../lib/native/executable/runs.hthr), [`Standalone::Made`](../../lib/native/whole.hthr), [`MadeSo`](../../lib/native/promised.hthr) | Checked by the kernel before bytes are written |

Because `Elf::read` and `Elf::read_program` know nothing of the writers, the writer and reader cannot silently agree on a private broken layout. Anything not yet formally modeled (relocations, dynamic linking, unsupported section or segment types) is rejected with `None`.

### Module map

| Area | Files | Responsibility |
| --- | --- | --- |
| **Reusable binary & arithmetic primitives** | [`lib/std/data/bytes.hthr`](../../lib/std/data/bytes.hthr), [`lib/std/num/pow2.hthr`](../../lib/std/num/pow2.hthr), [`lib/std/num/span.hthr`](../../lib/std/num/span.hthr) | Generic little-endian `Bytes` integer/row/table/C-string codec with proved round-trips, `Nat::is_pow2`, and non-overlapping `Nat::apart` spans |
| **Relocatable `.o` format & writer** | `lib/native/object/{constants,format,write}.hthr` | Named ELF64 gABI constants and row schemas, `Elf::read`, `Elf::object`, `object_reads` (100% `crates/k1`-replayed) |
| **Relocatable `.o` semantics, headers & guards** | `lib/native/object/{linked,placed,exported,guarded,header,program,outcome}.hthr` | `Elf::Loaded`, `Elf::Linked` (`Rights::Sound`, alignment, disjointness), `can_be_linked`, multi-routine layout (`placed`), `Elf::Exported`, precondition/aliasing guard stubs (`ud2` on failure), C99 header emission and structural soundness ([`header.hthr`](../../lib/native/object/header.hthr)), CLI proof hooks (`outcome`), plus negative/mutation controls in [`examples/object.hthr`](../../lib/native/examples/object.hthr) |
| **C99 & System V AMD64 ABI model** | `lib/native/c_abi/{types,layout,sysv,sound}.hthr`, [`lib/native/examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr) | Typed C99 ABI AST and printer, ISO C99 §6.7.2.1 struct/union layout, System V AMD64 psABI §3.2.3 parameter/return classification (100% `crates/k1`-replayed), and end-to-end `HeaderAbiSound` proving every emitted `.h` declaration lowers to `Native::plain_convention` |
| **Executable format** | [`lib/native/executable/format.hthr`](../../lib/native/executable/format.hthr) | `Elf::May`, `Elf::Segment`, `Elf::Stored` (BSS zero-fill via `with_zeros`), `Elf::Program`, `Elf::read_program`, `Elf::written_file`, `written_reads`, `program_reads` (100% `crates/k1`-replayed), plus negative/mutation controls in [`examples/executable.hthr`](../../lib/native/examples/executable.hthr) |
| **Single-function `heather run` harness** | `lib/native/executable/{started,starts,arguments,start,program,called,answer,begins,runs,outcome}.hthr` | `Elf::Started`, `can_be_started`, 2-segment wrapper binary (RW arg/result page + RX stub with 64-byte `.text` alignment padding calling the routine then `write(1, …)`), `Elf::Runs` stopping at `write` |
| **Whole-program `fn main` (`Standalone`)** | `lib/native/{whole,promised}.hthr`, `lib/native/machine/main.hthr`, `lib/native/machine/main/{elf,fds,frame,linux,room}.hthr`, [`lib/native/machine/world_goes.hthr`](../../lib/native/machine/world_goes.hthr) | `Standalone::Made` / `MadeSo`, 1 RX segment + 0..2 BSS `Stored` segments, `_start` prologue (`main_reserve.hthr` for fd 0/1/2 + `argc >= 0` `LastText` / `argv` setup + call + `exit_group`), dynamic `MAP_FIXED_NOREPLACE` `Growing` heap OOM semantics |
| **ELF → x86/Linux bridge** | `lib/x86/Thread/{Image,Start,Linux,Proceeds,WholeRun,Programs/Files}.hthr` | `Image::of` (`Elf::Program → Image`), `Elf::Is`, `Linux::Begins` (arbitrary stack location and `argc >= 0`), `Process`, `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh`, `Elf::Started::of` proving `Elf::Started` from `Linux::Begins` |

### What `Elf::read` accepts today (`ET_REL`)

[`lib/native/object/format.hthr`](../../lib/native/object/format.hthr) accepts only ELF64, little-endian, version 1, System V (`EI_MAG0..EI_MAG3` as 4 bytes `0x7f, 'E', 'L', 'F'`, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`, `EI_OSABI = 0`, `EI_ABIVERSION = 0`, 7 zero pad bytes), `ET_REL` (`1`), `EM_X86_64` (`62`), `e_entry = 0`, `e_phoff = 0`, `e_shoff >= 64` with `e_shoff % 8 == 0` and `e_shoff + e_shnum * 64 <= file.len()`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 0`, `e_phnum = 0`, `e_shentsize = 64`:

- Section 0 must be all zeros (`SHT_NULL`). Remaining sections must have `sh_addr = 0`, valid `sh_addralign` (`0` or a power of 2, stored on `Section.align`), zero `sh_link`/`sh_info`/`sh_entsize` on non-`SHT_SYMTAB` sections, strictly ascending non-overlapping file ranges starting at offset `>= 64` and disjoint (`Nat::apart`) from the section header table `[e_shoff, e_shoff + e_shnum * 64)`, `sh_type ∈ {SHT_PROGBITS(1), SHT_SYMTAB(2), SHT_STRTAB(3)}`, and `sh_flags ∈ {0, SHF_ALLOC|SHF_EXECINSTR(6)}`.
- Exactly one `SHT_SYMTAB` section (`sh_entsize = 24`, byte length divisible by 24), with all-zero symbol 0 and `sh_link` pointing to a `SHT_STRTAB` section whose byte 0 is `\0` (`.strtab[0] == 0`).
- `sh_info >= 1` splits local symbols (`Object::inside`, `st_info ∈ {1, 2}`) from global symbols (`Object::symbols`, `st_info ∈ {17, 18}`). Every symbol must have default visibility (`st_other = 0`), a valid section index (`1..shnum-1`, rejecting `SHN_UNDEF` and special indices), and `st_value + st_size <= section.len()`. Global symbols must have non-empty names and reside in a loaded section (`part.use_.is_loaded()`).
- Global symbol names must be pairwise distinct (`all_differ`, backed by `List::distinct_bit`). Local symbols (`Object::inside`) are exposed for debuggers and profilers (`tables`, `helper::mix`, `calls::f::preconditions`) and are intentionally unconstrained by `Elf::Linked`.

`Elf::object` emits four sections in fixed order: `.symtab`, `.text` (64-byte aligned, holding constant tables first, then built-ins, entrances, routines, and guard stubs), `.strtab`, and an empty `.note.GNU-stack` (`SHT_PROGBITS`, flags `0`).

### What `Elf::read_program` accepts today (`ET_EXEC`)

[`lib/native/executable/format.hthr`](../../lib/native/executable/format.hthr) accepts only ELF64, little-endian, version 1, System V (`e_ident[0..4]` as 4 magic bytes), `ET_EXEC` (`2`), `EM_X86_64` (`62`), `e_phoff = 64`, `e_shoff = 0`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 56`, `e_phnum <= 1000`, `e_shentsize = 0`, `e_shnum = 0`, `e_shstrndx = 0`:

- Program header 0 must be `PT_GNU_STACK` (`0x6474e551`) with `p_flags = PF_R|PF_W` (`6`) and all six unused fields (`p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`) equal to `0`.
- Every remaining program header must be `PT_LOAD` (`1`) with `p_filesz <= p_memsz`, `p_align = 4096`, `p_flags ∈ {PF_R(4), PF_R|PF_X(5), PF_R|PF_W(6)}` (no `RWX`), and `well_placed`:
  - `p_offset % 4096 == p_vaddr % 4096`,
  - strictly ascending, page-disjoint virtual ranges (`next_page(end) <= p_vaddr / 4096`),
  - `65536 <= p_vaddr`, and `p_vaddr + p_memsz + 4096 <= 2^47`.
- `e_entry` must fall inside an executable (`May::run`) segment (`s.address <= e_entry < s.address + s.content.len()`, checked via `Stored::size` in `can_store` so large BSS tails are never materialized).
- Segments with `p_filesz < p_memsz` represent zero-filled tails (BSS) via `Stored` and `with_zeros`.

Two writers target `Elf::read_program`:

1. **`heather run f args…` (`Elf::call_file`):** 2 `PT_LOAD` segments — `RW` data at `0x40_0000 + 232` (72-byte capture area for up to 9 return words + serialized arguments) and `RX` code at `0x1_0000_0000 + 232 + data.len()` (sets up registers, pads to a 64-byte boundary before the object's `.text`, calls `f`, stores results, invokes `write(1, …)` then `exit_group(0)`). The theorem `Elf::Runs` stops *at* the `write` syscall.
2. **`heather build`/`run main.hthr` (`Standalone`):** 1 `RX` segment starting at `0x4000B0`, `0x4000E8`, or `0x400120` (depending on whether 0, 1, or 2 BSS segments follow) plus 0..2 `RW` BSS `Stored` segments for I/O buffers (`room_part` in [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr)). The theorem `Standalone::Made` (or `MadeSo` for `RoomVec`/`Growing` programs) proves the full syscall trace against `Process` + `Linux::Begins` through `exit_group`.

### Current test coverage

- [`crates/k1-cli/tests/objects.rs`](../../crates/k1-cli/tests/objects.rs) and [`separate_compilation.rs`](../../crates/k1-cli/tests/separate_compilation.rs): compile object files, link against C/C++ callers with `cc`/`c++` (and up to four linkers where installed: `ld.bfd`, `ld.gold`, `lld`, `mold`), compare results against C reference implementations, test type-alias constructor names in `.h` headers, verify `header_right`/`header_valid`/`header_abi_sound` and byte-tamper rejection on both `fn file` and `fn header` in `proof.hthr`, guard-failure `SIGILL`, empty/`NULL` buffers, and page-boundary buffers.
- [`crates/k1-cli/tests/executables.rs`](../../crates/k1-cli/tests/executables.rs), [`executables_with_files.rs`](../../crates/k1-cli/tests/executables_with_files.rs), and [`executables_with_memory.rs`](../../crates/k1-cli/tests/executables_with_memory.rs): build and execute standalone Linux binaries (`cat`, `wc`, `grep`, `last_first`, `primes`, full-disk error status, slow pipes, 3,000 arguments, 100 KB arguments, raw Linux `execve(bin, {NULL}, envp)` with `argc == 0`, closed fds 0/1/2, and dynamic `Growing`/`RoomVec` heap OOM).
- [`lib/native/examples/object.hthr`](../../lib/native/examples/object.hthr), [`lib/native/examples/executable.hthr`](../../lib/native/examples/executable.hthr), and [`lib/native/examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr): unit proofs that damaged object/executable files are rejected by `Elf::read` and `Elf::read_program`, mutation controls (`crossed_is_wrong`, `shifted_entry_is_not_tiny`), and C99/System V ABI negative controls (oversized 24-byte struct, oversized union, unpadded pair packing into `rax`).
- [`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) (`elf_format_in_the_small_kernel`): replays `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` through the small reference kernel `crates/k1` with zero unfinished declarations.

---

## 2. Correctness improvements to the current formalization

Status of the nine targeted soundness, precision, and hygiene fixes to the existing specs:

| # | Location | Status | Summary |
| --- | --- | --- | --- |
| 1 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read`) | **Done** | Enforces `e_shoff >= 64`, `e_shoff % 8 == 0`, `e_shoff + e_shnum * 64 <= file.len()`, and `Nat::apart` non-overlap between every section payload and the section header table |
| 2 | [`object/format.hthr`](../../lib/native/object/format.hthr), [`linked.hthr`](../../lib/native/object/linked.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr) | **Done** | Validates `sh_addralign == 0 \|\| Nat::is_pow2(sh_addralign)`, stores `Section.align`, requires `s.align <= 1 ∨ place(k) % s.align == 0` in `Elf::Linked`, and pads `call_of` to a 64-byte boundary before `.text` |
| 3 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`names_in`, `read_symbol`) | **Done** | Requires `.strtab[0] == 0`, non-empty global symbol names, and `part.use_.is_loaded()` for global symbols |
| 4 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read_part`) | **Done** | Requires `sh_link = 0`, `sh_info = 0`, and `sh_entsize = 0` on `SHT_PROGBITS` and `SHT_STRTAB` (`valid_meta`) |
| 5 | [`object/linked.hthr`](../../lib/native/object/linked.hthr) (`Loaded`, `Linked`) | **Mostly done** | Added `sound: Rights::Sound(own)`, alignment, and pairwise section disjointness (`apart`) to `Elf::Linked` and `can_be_linked`; per-section `R`/`RX`/`RW` permissions remain for `.rodata`/`.data`/`.bss` in [§3A](#a-essential-features-for-compilation) |
| 6 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`read_program`) | **Done** | Enforces `entry_in_segments` (`e_entry` inside a `May::run` segment) and checks `entry_in_stored` via `Stored::size` in `can_store` without materializing BSS tails |
| 7 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`after_stack`) | **Done** | Enforces all six unused `PT_GNU_STACK` fields (`p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`) are `0` via `Bytes::all_zero` |
| 8 | [`object/constants.hthr`](../../lib/native/object/constants.hthr) | **Done** | Extracted all ELF64 gABI constants (`EI_MAG0..EI_MAG3`, `ET_REL`/`ET_EXEC`/`ET_DYN`, `EM_X86_64`, `PT_LOAD`, `PT_GNU_STACK`, `PF_*`, `SHT_*`, `SHF_*`, `STB_*`, `STT_*`, `STV_DEFAULT`) and row schemas into a shared module |
| 9 | [`lib/native/examples/executable.hthr`](../../lib/native/examples/executable.hthr) | **Done** | Added refusal theorems for malformed executables (bad magic, wrong machine, executable/nonzero `PT_GNU_STACK`, `RWX`, `e_entry` out of bounds or in non-exec segment, `p_memsz < p_filesz`, misaligned offset, low vaddr, same-page segments) plus `shifted_entry_is_not_tiny` |

---

## 3. Missing fundamental features: compilation vs. comparing to foreign code

ELF serves two distinct purposes in Heather: **emitting** proved object files and executables from our own compiler, and **reading** foreign ELF files built by GCC, Clang, `rustc`, or hand-written assembly (for differential testing, code-size/speed comparisons, and verifying properties of foreign binaries as in [`foreign-binaries-survey.md`](../surveys/foreign-binaries-survey.md) and [`foreign-code-checked-properties.md`](../../issues/foreign-code-checked-properties.md)).

### A. Essential features for compilation

Ordered roughly by compiler dependency:

1. **Read-only, writable, and zero-initialized sections (`.rodata`, `.data`, `.bss`).**
   - Today, constant tables sit at the start of `.text` (executable!) in both `.o` files and standalone executables, even though `executable/format.hthr` already has `May::read` (`PF_R`).
   - Add `Use::read` (`SHF_ALLOC`), `Use::write` (`SHF_ALLOC | SHF_WRITE`), and `Kind::nobits` (`SHT_NOBITS`, zero file bytes with nonzero `sh_size`) to `object/format.hthr`, and emit constant tables in `.rodata` (for `.o`) and a `May::read` segment (for executables). This removes constant data from executable pages and aligns with [`elf64-structured-image.md`](../../issues/elf64-structured-image.md).
2. **Relocations (`SHT_RELA`) and undefined symbols (`SHN_UNDEF`).**
   - Once constant tables leave `.text`, or once Heather calls an external C/Rust function ([`c-functions-are-axioms.md`](../../issues/c-functions-are-axioms.md)), or when linking multiple Heather `.o` files, the linker must patch cross-section and cross-file references.
   - Start with the minimal x86-64 relocation subset: `R_X86_64_PC32` (2), `R_X86_64_PLT32` (4), `R_X86_64_64` (1), and `R_X86_64_REX_GOTPCRELX` (42) for PIC.
   - Semantics in `Elf::Linked`: a `SHT_RELA` section targeting section `s` specifies that the loaded bytes of `s` equal `apply_relas(s.content, relas, place, address)` rather than raw `s.content`, with explicit range checks (`signed32` fit for `PC32`/`PLT32`). This keeps `Elf::Linked` clean and compositional.
3. **Target / ISA parameterization.**
   - [ARM](arm-design.md) (`EM_AARCH64 = 183`) and future targets (`EM_RISCV = 243`) share almost all of `object/format.hthr` and `executable/format.hthr`.
   - Parameterize `Header` / `Program` by an `Arch` record carrying `e_machine`, `EI_DATA` (endianness), `e_flags`, minimum/maximum page size (`4096` on x86-64, `4096`/`16384`/`65536` on ARM64 Linux — note `page = 4096` is currently hardcoded in `executable/format.hthr`), and ISA-specific relocation kinds.
4. **Static PIE (`ET_DYN` without `PT_INTERP`).**
   - Eliminates hardcoded load addresses (`0x400000`, `0x1_0000_0000`) and gives ASLR on modern Linux kernels without adding a dynamic linker. Because Heather's emitted `.text` is already RIP-relative, a single-segment static PIE needs zero dynamic relocations; a multi-segment static PIE (`RX` + `R` + `RW` BSS) needs only uniform load-bias relocation (guaranteed by Linux and standard ELF loaders for all `PT_LOAD` segments of an `ET_DYN` image) or a tiny `_start` self-relocation loop over `R_X86_64_RELATIVE` if absolute pointers ever appear in data.
5. **Debug and unwind metadata (`.eh_frame` and DWARF `.debug_line` / `.debug_info`).**
   - Today `gdb` sees local function names (`Object::inside`), but has no source line numbers and must heuristically guess call stacks without `.eh_frame` (CFI).
   - Crucial property: DWARF debug sections are non-`SHF_ALLOC` (`Use::none`), and `.eh_frame` is read-only metadata never executed by Heather code. Letting `Elf::read` pass them through as opaque/typed metadata that `Elf::Linked` ignores adds zero trust surface to functional proofs while making debugging and profiling (`perf`, `gdb`, `lldb`) work properly. (For `.eh_frame`, a separate optional theorem can verify frame-offset accuracy against `frame.hthr`.)
6. **Packaging, notes, and ecosystem interop.**
   - **`PT_NOTE` / `SHT_NOTE`:** standard home for GNU build IDs (`NT_GNU_BUILD_ID`), Heather's printed System Contract metadata, and bundled proof receipts / hashes ([`certificates-bundled-with-a-binary.md`](../../issues/certificates-bundled-with-a-binary.md)).
   - **Static archives (`.a`):** standard `ar` format wrapping multiple proved `.o` files (needed for multi-module libraries shipped to C/Rust).
   - **Rust bindings:** emit `extern "C"` declarations and safe Rust wrappers (`&[u8]`, `&mut [u8]`) alongside C `.h` headers (restoring what the previous toolchain had in `legacy-final-2026-12:crates/cli/src/linked.rs`).
   - **Dynamic linking (later):** `PT_INTERP`, `PT_DYNAMIC`, `.dynsym`/`.dynstr`, `.gnu.hash`/`.hash`, `.got`/`.plt`, `PT_GNU_RELRO`, `ET_DYN` shared libraries (`.so`). Deferred until Heather programs call libc or ship `.so` plugins, because dynamic linkers (`ld-linux.so`, `musl`) add a large, complex loader surface.

### B. Essential features for comparing to and analyzing foreign code

Today, `Elf::read` and `Elf::read_program` reject almost every binary produced by GCC, Clang, or `rustc` — not because those binaries are malformed, but because our parser deliberately fuses *parsing* with *the narrow subset we currently prove about*:

| Foreign ELF feature | Why GCC / Clang / `rustc` emit it | Current Heather reader |
| --- | --- | --- |
| `EI_OSABI = 3` (`ELFOSABI_LINUX`) | Used whenever GNU extensions (`STT_GNU_IFUNC`, `STB_GNU_UNIQUE`) appear | Rejected (`system` must be `0`) |
| `ET_DYN` executables | Default PIE builds on every modern Linux distro | Rejected (`kind` must be `2`) |
| Section headers in executables (`e_shnum > 0`) | Present in all unstripped executables and most stripped ones (`.shstrtab`, `.symtab`, `.dynsym`) | Rejected (`e_shnum` must be `0`) |
| `PT_PHDR`, `PT_INTERP`, `PT_DYNAMIC`, `PT_NOTE`, `PT_TLS`, `PT_GNU_EH_FRAME`, `PT_GNU_RELRO`, `PT_GNU_PROPERTY` | Standard program headers in every toolchain binary | Rejected (only `PT_GNU_STACK` at index 0 + `PT_LOAD`) |
| `PT_GNU_STACK` absent or not at phdr index 0 | `ld`/`lld`/`mold` routinely place `PT_PHDR` and `PT_LOAD` before `PT_GNU_STACK` | Rejected (`after_stack` requires index 0) |
| Shared-page adjacent `PT_LOAD` segments, or `p_align > 4096` (e.g. `2 MiB` / `64 KiB`) | `lld` and `mold` align segments to `0x1000` or `0x200000`, and `ld.bfd` sometimes shares a boundary page between `R` and `RX` or `R` and `RW` | Rejected (`p_align` must be `4096`, strict page separation) |
| `SHT_RELA`, `SHT_NOBITS`, `SHT_NOTE`, `SHT_GROUP`, `SHT_INIT_ARRAY`, `SHT_FINI_ARRAY`, `SHF_MERGE \| SHF_STRINGS`, `SHF_INFO_LINK`, `SHF_GROUP` | Emitted in nearly every `.o` file (`-ffunction-sections`, string literals, constructors, COMDAT) | Rejected |
| `STB_WEAK`, `STT_SECTION`, `STT_FILE`, `STT_NOTYPE`, `STT_OBJECT`, `STV_HIDDEN`, `SHN_UNDEF`, `SHN_ABS`, `SHN_COMMON`, `SHN_XINDEX` | Standard symbols in every `.o` (`STT_FILE`, `STT_SECTION` locals for relocations, weak symbols in C++/Rust) | Rejected |
| Unordered file offsets between sections, or `p_offset = 0` covering headers | Linkers lay out sections independently of section-table index order | Rejected (`read_parts` requires strictly increasing offsets by table order) |

**Architectural solution: split parsing from execution semantics.**

Keep the trust boundary crystal clear by separating two layers:

1. **General ELF64 parser (`Elf::parse_file` / `Elf::parse_object` / `Elf::parse_program`):** Accepts the full standard ELF64 specification cleanly — arbitrary section/phdr ordering, known section/segment types, unknown non-`SHF_ALLOC` / non-`PT_LOAD` records preserved with raw tags, `ET_REL`/`ET_EXEC`/`ET_DYN`, `SHT_RELA`, `STB_WEAK`, `SHN_UNDEF`/`SHN_ABS`/`SHN_XINDEX`, and section headers inside executables — while still enforcing every structural well-formedness rule of the gABI (bounds, alignment, table entry sizes, non-overlapping `PT_LOAD` virtual mappings, valid string/section references).
2. **Semantic filters (`Linkable(obj)` / `Startable(prog)`):** Small, auditable predicates defining the exact subset whose runtime behavior `Elf::Linked` and `Linux::Begins` model today. `Elf::read` and `Elf::read_program` become `parse` followed by `Linkable`/`Startable`.

This gives us two immediate capabilities without loosening a single soundness theorem:
- **Foreign-binary inspection and equivalence checking:** Heather can parse a GCC/Clang/`rustc` `.o` or executable, extract its `.text` slice, symbol table, and relocations, and compare its machine code or check security/safety properties (`issues/foreign-code-checked-properties.md`) directly inside Heather.
- **Cross-tool differential validation:** Every Heather-emitted `.o` and executable can be parsed both by Heather and by `llvm-readobj`/`readelf`/`LinkSem`, and foreign binaries can be parsed by both to hillclimb parser coverage (see [§7](#7-external-elf-test-suite-for-hillclimbing)).

---

## 4. Unifying `main` (`Standalone`) and single-function (`heather run`) executables

Today Heather maintains **two separate executable pipelines** sharing only `executable/format.hthr`:

| Dimension | `heather run f args…` (`lib/native/executable/`) | `heather build`/`run main.hthr` (`Standalone`) |
| --- | --- | --- |
| Modules | `lib/native/executable/` (excluding `format.hthr`) | `whole.hthr`, `promised.hthr`, `machine/main/` |
| Loader hypothesis | `Elf::Started` (proved from `Linux::Begins` via `Files.hthr`) | `Process` + `Linux::Begins` directly |
| Segments | 2 `PT_LOAD` (`RW` data at `0x4000E8` + `RX` code at `0x1_0000_0000 + …`) | 1 `RX` (`0x4000B0`/`0xE8`/`0x120`) + 0..2 BSS `Stored` segments |
| Proof endpoint | Stops *at* `write(1, …)` (`Elf::Runs`) | Full syscall trace through `exit_group` (`Standalone::Made` / `MadeSo`) |
| Argument & result handling | Hardcoded into ELF data segment by unproved Rust (`run.rs`/`start.rs`); capped at ≤6 arg words, ≤9 result words, no heap | Proved `argv` reader + proved `Write` formatting + `RoomVec`/`Growing` heap |
| Binary caching across runs | Rebuilds & re-proves a new ELF whenever arguments change | Binary is independent of `args`, cached once per function |
| Recursion | Allowed (no fixed stack bound in theorem) | Currently refused (`no_recursion` — needs stack bound or probe) |
| Guard failure | `ud2` (`SIGILL`), interpreted by Rust | Can return a clean error message and exit status |

### Recommendation: unify onto `Standalone` in two stages

**Keep `executable/format.hthr` as the shared ELF64 format spec, and retire the specialized `lib/native/executable/` harness.**

**Stage 1 — Synthesize a proved `fn main` for `heather run f args…`.**
Instead of compiling a custom 2-segment register-dumping ELF with arguments baked into its data segment, `heather run f args…` generates a tiny Heather wrapper:

```heather
fn main(args: List<Text>, out: &mut impl Write, errors: &mut impl Write) → Result<u8, Error> {
    // Parse `args` into `f`'s typed arguments using proved `std` parsers,
    // check decidable preconditions (writing a clear message to `errors` on failure),
    // call `f`, and format the result to `out`.
}
```

Compiling that wrapper through the existing `Standalone` path delivers five wins at once:
1. **Eliminates the Rust `heather run` I/O trust gap** (see [§6](#6-closing-the-remaining-rust-trust-gaps)): argument parsing, result serialization, and stdout/stderr writes become proved Heather code covered through `exit_group`.
2. **One executable theorem (`Standalone::Made`/`MadeSo`) and one loader assumption (`Linux::Begins`):** `Elf::Started` and `Files.hthr`'s `Started::of` bridge can be retired.
3. **Lifts artificial limits:** functions with >6 argument words, >9 result words, `Text`, `RoomVec`, or heap-backed return values work identically in `heather run` and `fn main`.
4. **Argument-independent caching:** `heather run main::sum 10,20,12` and `heather run main::sum 1,2,3` reuse the exact same compiled and proved binary, skipping compilation and kernel proof checking on repeat invocations with different inputs.
5. **Better UX on bad inputs:** failed preconditions or malformed arguments print a structured error message instead of dying with `SIGILL` and relying on Rust to guess why.

**Prerequisites before retiring `lib/native/executable/`:**
1. **Recursion in `Standalone`:** `heather run` currently executes recursive functions (`fib`, tree walks), while `Standalone` refuses recursion because `main_words` requires a static stack size. Unifying requires either a proved depth bound from the termination measure or stack probing with an explicit stack-overflow outcome (see [§5](#5-minimizing-assumptions-across-weird-loaders-kernels-and-linkers) and [`compiler-design.md` §14](compiler-design.md#recursion)).
2. **Fast, cached `std` parsing and formatting routines:** compiling a wrapper that parses `u64`/`Bool`/`List<u8>` and formats structs/enums must stay under a fraction of a second (via compiled/cached library routines and `register native` splitting so the generated `main` itself is tiny).
3. **Preserving the exact precondition contract:** any undecidable precondition (which `heather run` cannot decide at runtime) must still be refused cleanly before running, matching today's behavior.

**Stage 2 — Clean module unification.**
Once the harness files (`started`, `starts`, `arguments`, `start`, `program`, `called`, `answer`, `begins`, `runs`, `outcome`) are retired, reorganize the remaining format specs under one namespace/directory (e.g. `lib/native/elf/`: `constants`, `row`, `object`, `executable`, `linked`) so shared ELF64 types (`Header`, `Arch`, `Row`, `May`/`Use`) live in one place rather than `executable/format.hthr` reaching into `object/format.hthr` and `object/write.hthr`.

---

## 5. Minimizing assumptions across weird loaders, kernels, and linkers

A binary proved under `Linux::Begins` or `Elf::Linked` is only as reliable as the assumptions those records place on the host environment. Real-world Linux kernels, older kernels, `qemu-x86_64`, gVisor, WSL1, FreeBSD Linuxulator, seccomp sandboxes, minimal unikernels, and alternative linkers routinely violate undocumented "usual Linux" habits.

Heather already has a strong model for how to handle host quirks: `Process` makes **zero** assumptions about initial GPR values beyond `RIP`/`RSP`, forces `cld` before string instructions, assumes `RCX`/`R11`/flags are clobbered by `SYSCALL`, and does **not** assume fds `0`, `1`, `2` are open at `execve` (discharging that with the proved 90-byte `main_reserve.hthr` prologue). Apply the exact same discipline to the remaining loader assumptions:

| Assumption today | Where it lives | What breaks it in the wild | How to eliminate or shrink it |
| --- | --- | --- | --- |
| **`stack.low >= 2^46`** | *Eliminated* ([`Start.hthr`](../../lib/x86/Thread/Start.hthr), [`Linux.hthr`](../../lib/x86/Thread/Linux.hthr), [`Proceeds.hthr`](../../lib/x86/Thread/Proceeds.hthr), [`later.hthr`](../../lib/native/machine/later.hthr)) | `qemu-x86_64`, gVisor, WSL1, FreeBSD Linuxulator, low-`mmap_base` / 39-bit VA kernels, sandboxes | **Done:** removed `Linux::Begins.high`, `later_range`, and `Native::Clear`. `Linux::Returned.fresh` models `MAP_FIXED_NOREPLACE`'s real non-overlap contract (`¬own.Owned(la)` on success), deriving heap/stack/image disjointness dynamically via `ClearGiven` (and handling any `-EEXIST` collision cleanly through `AllOrOutOfMemory`). Future enhancement: add hint-free `mmap(NULL, …)` fallback if a kernel actually places the stack inside `2^36..` |
| **Fixed `ET_EXEC` addresses** (`0x400000`, `0x1_0000_0000`, `0x1000_0000`) | [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr) | Loaders requiring PIE/ASLR, high `vm.mmap_min_addr`, custom containers/unikernels | Emit **static PIE (`ET_DYN`)**. Heather's code is already RIP-relative; `Linux::Begins` then quantifies over any page-aligned load bias `base` chosen by the loader, with all `PT_LOAD` segments shifted by `base` |
| **Non-page-aligned first `PT_LOAD`** (`p_offset = 0xB0`/`0xE8`/`0x120`, `p_vaddr = 0x4000B0`/…) | [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr) | Minimal ELF loaders that reject non-page-aligned `p_vaddr`; also causes Linux to round down to `0x400000`, silently mapping the ELF header & phdrs as **`RX`** | Place ELF header + phdrs in a page-aligned `PF_R` segment (`p_offset = 0, p_vaddr = 0x400000`, or `0x0` in static PIE) and start the `PF_R \| PF_X` code segment on the next page (`0x401000`), costing at most 4 KiB of file/VA padding while eliminating executable headers and matching every standard loader |
| **Pre-mapped `stack.below`** (`program.room` bytes live below `RSP`) | `Linux::Begins.stack` ([`Start.hthr`](../../lib/x86/Thread/Start.hthr)) | Linux lazy stack growth (a single `sub rsp, N` with `N > 4096` can skip the guard page and `SIGSEGV`), tightened `ulimit -s`, non-growing stacks in emulators/sandboxes | Port the two proved stack providers from [`system-contract-design.md`](system-contract-design.md): (1) **page-touch probing** (`StackTouch`: touch one byte per 4 KiB page for frames > 4 KiB), and (2) optional **`--stack segment`** (put the entire fixed stack in a BSS `PT_LOAD` segment and switch `RSP` at `_start`, removing kernel stack-growth assumptions completely) |
| **`argc >= 1`** | *Eliminated* ([`Start.hthr`](../../lib/x86/Thread/Start.hthr), [`last_text.hthr`](../../lib/native/machine/last_text.hthr), [`arguments.hthr`](../../lib/native/arguments.hthr)) | Linux < 5.18, older QEMU user-mode, FreeBSD Linuxulator, or custom `execve(path, {NULL}, envp)` callers | **Done:** `LastText::code` skips the scan loop on `r9 == 0`, `Arguments::{count,name,words}` return `0`/`b""`/`[]` cleanly on `argc == 0`, `Linux::Begins` generalizes to arbitrary `Command.argv` (`argc >= 0`), and `a_program_runs_with_empty_argv_argc_zero` tests real Linux `execve(bin, {NULL}, envp)` |
| **Non-executable stack (`PT_GNU_STACK`)** | `Image::rights`, `after_stack` ([`executable/format.hthr`](../../lib/native/executable/format.hthr)) | Minimal kernels / non-Linux ELF loaders that ignore `PT_GNU_STACK` and leave the stack `RWX` | **Already minimal:** `Image::rights` setting `code = None` on the stack only restricts what our own thread may jump to (it does not assume hardware NX enforcement), while emitting `PT_GNU_STACK` (`PF_R \| PF_W`, zero sizes) gives defense-in-depth |
| **Default `SIGPIPE` termination** | [`outside-world-design.md` §14](../language/outside-world-design.md#14-what-machine-code-has-to-give) | Any pipe consumer closing early (`prog \| head -n 1`) kills the process unless `SIGPIPE` is ignored | Either ignore `SIGPIPE` at `_start` via `rt_sigaction` (so broken pipes surface cleanly as `-EPIPE` `Result::Err`) or declare `SIGPIPE` handling explicitly in the binary's System Contract |
| **`p_align = 4096` hardcoded** | `executable/format.hthr` | 16 KiB / 64 KiB page systems (ARM64 Linux, Apple Silicon Linux VMs) | Parameterize segment alignment by target max page size (`4096` on x86-64, `65536` on AArch64) |
| **Linker diversity for `.o` files** | [`object/format.hthr`](../../lib/native/object/format.hthr), [`object/write.hthr`](../../lib/native/object/write.hthr) | Strict linkers (`ld.bfd`, `ld.gold`, `lld`, `mold`, musl/glibc static PIE) rejecting missing `.strtab[0] = 0`, invalid `sh_addralign`, or unexpected `.note.GNU-stack` flags | Fix items 1–4 in [§2](#2-correctness-improvements-to-the-current-formalization), emit standard `SHT_PROGBITS` `.note.GNU-stack` with flags `0` (already done), and run CI link tests across all installed linkers |
| **`Undisturbed` / `Heeds`** | `lib/x86/Thread` | External `ptrace`, `/proc/pid/mem`, asynchronous signal handlers, kernel bugs | Irreducible OS trust boundary — keep it explicit and small, and publish a machine-readable **System Contract** (printed on `heather build --contract` and optionally embedded in a `PT_NOTE` section, as designed in [`system-contract-design.md`](system-contract-design.md)) summarizing the exact CPU features, syscalls, stack bound, and loader hypotheses each binary relies on |

**Rule of thumb:** If an assumption can be discharged by <100 bytes of proved `_start` code (like `main_reserve.hthr` for closed fds 0/1/2, `argc == 0` handling, or stack-probe touches), discharge it in code. If it is genuinely irreducible (CPU semantics, `SYSCALL` contract, `PT_LOAD` mapping), state it once in `Linux::Begins` and surface it in the binary's System Contract.

---

## 6. Closing the remaining Rust trust gaps (`.h` header and `heather run` I/O)

As [`docs/trust-base.md`](../trust-base.md#compiled-programs) notes honestly, even when the ELF bytes themselves are kernel-checked, two Rust boundaries historically sat outside the proofs — one is now closed for C99 `.h` headers, and one remains for `heather run`:

### 1. C header generation — **Closed for C99 `.h` (`header.hthr` + `lib/native/c_abi/`)**

Previously, an unproved Rust module (`c_header.rs`, now deleted) and `shape()` in [`crates/k1-cli/src/build/native/compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) hand-computed System V AMD64 struct layouts, padding (`uint8_t unused[8 - bytes]`), `const` qualifiers, and C declarations. The December 2026 audit ([`audit-2026-12-25.md`](../infrastructure/audit-2026-12-25.md)) caught a real bug in `compile.rs` (`trial.import(id + i)` corrupted enum constructor names through type aliases — fixed via `Elaborated::constructors_of` in [`crates/k1-modules/src/lazy.rs`](../../crates/k1-modules/src/lazy.rs), with a regression test in [`objects.rs`](../../crates/k1-cli/tests/objects.rs)).

That unproved C header generator is now retired:

- [`lib/native/object/header.hthr`](../../lib/native/object/header.hthr) emits the `.h` bytes directly inside Heather from verified `Export` / `Facts` / `Contents` + source-only `ExportDoc` via `Native::Header::emit_contents_header` (invoked in the same kernel batch as `file_outcome` via `Native::header_outcome` in [`outcome.hthr`](../../lib/native/object/outcome.hthr)).
- [`lib/native/c_abi/`](../../lib/native/c_abi/sound.hthr) (`types`, `layout`, `sysv`, `sound`) formalizes the ABI-relevant subset of ISO C99 (§6.7.2.1 struct/union layout, §6.7.2.2 enum numbering) and System V AMD64 psABI §3.2.3 parameter/return classification, proving `HeaderAbiSound`: every emitted declaration matches `print_export_decl`, every struct fits in `<= 16` bytes with field 0 at offset `0` (`rax`) and field 1 at exact byte offset `8` (`rdx`), parameter places match `Native::plain_convention(f).args`, and return classification matches `Native::result_places(Native::plain_convention(f), f.ways)`. (Proving Theorem 3 caught and fixed a real bug where empty `ways = []` fell through to `uint64_t` instead of `void`.)
- Every object `proof.hthr` emitted by `heather build` now pins the `.h` bytes (`theorem header_right`) and proves `theorem header_valid` and `theorem header_abi_sound`. What remains in the Rust boundary is only passing source names/signatures and constructor names into `header_entries`, plus empirical C/C++ cross-checks against real `cc`/`c++` compilers in [`objects.rs`](../../crates/k1-cli/tests/objects.rs).

### 2. Unproved `heather run` CLI I/O (`run.rs` + `run/start.rs`)

For single-function execution (`heather run f args…`), [`crates/k1-cli/src/run.rs`](../../crates/k1-cli/src/run.rs) and [`crates/k1-cli/src/run/start.rs`](../../crates/k1-cli/src/run/start.rs) still perform unproved Rust work on both sides of the binary:

- parsing CLI text into `Native::Word` / byte buffers;
- hardcoding segment addresses (`DATA = 0x40_0000`, `CODE = 0x1_0000_0000`, `HEADERS = 232`) to assemble/inspect the wrapper;
- reading raw bytes from the child's stdout after `Elf::Runs` ends at `write(1, …)`, chasing returned pointers into the dumped data segment, interpreting `SIGILL` as precondition failure, and pretty-printing the result.

*(Separately, [`crates/k1-cli/src/processor/measure.rs`](../../crates/k1-cli/src/processor/measure.rs) writes a raw unverified ELF for hardware microbenchmarking in `heather processor`; that affects only optimization heuristics, never compiled user code or proofs.)*

### Staged TODO: finishing the remaining boundary

1. **Done (C99 `.h`) — Emit `.h` in Heather and prove against a formal C99/SysV ABI model:** [`lib/native/object/header.hthr`](../../lib/native/object/header.hthr) + `lib/native/c_abi/{types,layout,sysv,sound}.hthr` wired into [`compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) with `header_right`, `header_valid`, and `header_abi_sound` in every `proof.hthr`; `c_header.rs` retired.
2. **Next — Move `heather run` I/O into Heather via `Standalone` unification ([§4](#4-unifying-main-standalone-and-single-function-heather-run-executables)):** once `heather run f args…` synthesizes a `Standalone` `fn main`, CLI argument parsing, precondition reporting, result formatting, and stdout/stderr writes become ordinary Heather code proved through `exit_group`. Rust is reduced to spawning the checked binary and forwarding stdio/exit status.
3. **Future — Apply the same C-ABI pattern to Rust `extern "C"` + `#[repr(C)]` bindings:** emit safe Rust wrappers alongside `.h` headers and prove their `#[repr(C)]` layout and `extern "C"` signatures against `lib/native/c_abi/` while cross-checking with real `rustc` integration tests.

---

## 7. External ELF test suite for hillclimbing

Hand-written tests and four local linkers cover Heather's own output shape well, but they do not exercise the dark corners of the ELF64 specification or real-world toolchains. Importing a curated, permissively licensed external test corpus gives us a concrete, measurable target to hillclimb against as both the parser and emitter mature.

### Permissively licensed candidate suites

*(GNU `binutils` and `elfutils` test suites are GPL/LGPL and should not be vendored directly into the repository. The suites below are Apache-2.0, MIT, or BSD-2/3-Clause — compatible with Heather's existing `vendor/` practice, e.g. [`vendor/sequent-isa`](../../vendor/sequent-isa/README.md).)*

| Suite | Upstream source | License | What it contributes |
| --- | --- | --- | --- |
| **LLVM (`llvm-readobj`, `Object`, `lld`, `yaml2obj`)** | `llvm/llvm-project` (`llvm/test/tools/llvm-readobj/ELF/`, `llvm/test/Object/`, `lld/test/ELF/`) | Apache-2.0 WITH LLVM-exception | Hundreds of tiny, human-readable `yaml2obj` specs targeting single ELF64 corner cases (truncated tables, `SHN_XINDEX`, bad `sh_link`/`sh_info`, relocations, phdr overlaps, notes, alignment) |
| **REMS `LinkSem`** | `rems-project/linksem` | BSD-2-Clause | Formal Lem ELF+DWARF specification and multi-platform validation corpus (tested against ~5,000 real binaries); gold-standard formal spec to cross-check our gABI interpretation |
| **`gimli-rs/object`** | `gimli-rs/object` (`tests/`) | Apache-2.0 / MIT | Clean valid and malformed ELF64 relocatable/executable fixtures tested across Rust ecosystems |
| **`m4b/goblin`** | `m4b/goblin` (`tests/bins/`) | MIT | Compact valid and fuzzed/malformed ELF64 parser test cases |
| **`rui314/mold`** | `rui314/mold` (`test/elf/`) | MIT | Practical modern linker edge cases: `.rodata`, `SHT_RELA`, static PIE, visibility, `SHF_MERGE`, alignment, DWARF, `.eh_frame` |
| **Go `debug/elf` & `elftoolchain`** | `golang/go` (`src/debug/elf/testdata/`), `elftoolchain` / FreeBSD | BSD-3-Clause / BSD-2-Clause | Compact, cleanly licensed valid/corrupted ELF64 binaries and strict gABI header checks |
| **Corkami ELF PoCs** | `corkami/pocs` (`ELF/`) | BSD-3-Clause | Minimal, weird, and adversarial ELF64 binaries (overlapping headers, odd `p_offset`/`p_vaddr`, minimal valid Linux executables) for stress-testing loader assumptions and parser strictness |

### How to structure the hillclimbing harness

Vendor selected fixtures (with upstream commit hashes and license notices) under `vendor/elf-tests/`, organized into four buckets with tracked scoreboards:

1. **Malformed / must-reject:** corrupted magic, truncated headers/tables, overlapping sections or `PT_LOAD` pages, out-of-bounds `sh_offset`/`st_name`, invalid `sh_entsize`/`sh_link`, bad `p_offset % p_align`. Oracle: Heather's parser must return `None` (0 false accepts).
2. **Valid inside Heather's current semantic subset:** must return `Some`, and every parsed section/segment/symbol field must match `llvm-readobj --elf-output-style=JSON` (and `LinkSem` where applicable).
3. **Valid outside Heather's current subset (the hillclimbing denominator):** real GCC/Clang/`rustc`/`lld`/`mold` binaries and `yaml2obj` fixtures using features from [§3](#3-missing-fundamental-features-compilation-vs-comparing-to-foreign-code) (`SHT_RELA`, `.rodata`/`.bss`, `ET_DYN`, `SHN_XINDEX`, etc.). As each feature lands, cases graduate from bucket 3 to bucket 2, giving an objective progress metric.
4. **Weird-loader execution matrix:** run Heather-emitted executables across native Linux, `qemu-x86_64`, lowered `ulimit -s`, closed fds 0/1/2, `argc = 0`, and link Heather-emitted `.o` files across `ld.bfd`, `ld.gold`, `lld`, and `mold`.

### Performance prerequisite: compiling the ELF parser natively

Evaluating `Elf::read` or `Elf::read_program` inside `k1-arena` over hundreds of real ELF binaries (kilobytes to megabytes each) will be prohibitively slow: the current specification operates on linked `List<u8>` via `drop`/`take` and unary `ℕ` arithmetic.

That makes the ELF parser an ideal **native-compiler dogfooding target**:

- Keep the simple `List<u8>` / `ℕ` parser as the readable specification (or refactor it onto indexed slices once clean).
- Write a fast compiled implementation operating directly on `List<u8>` as a machine byte buffer with `u64` offsets and bounds checks (using `u64` little-endian loads), proved equivalent to the specification (`fast_read(buf) = Elf::read(buf)`).
- Compile it natively with `heather build` (once compiled functions handle the needed data types / `RoomVec` or fixed-buffer output). Running the full external ELF test suite then takes milliseconds instead of hours, and every parser run simultaneously tests Heather's own compiler on a real systems program.

---

## 8. Improving `k1` and independent replay

[`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) now replays the core ELF64 format/writer proofs (`native/object/{constants,format,write}`, `native/executable/format`) **and** the C99/System V AMD64 ABI layout and classification proofs (`native/c_abi/{types,layout,sysv}`) through the small reference kernel (`crates/k1`) with zero unfinished declarations (`elf_format_in_the_small_kernel`), alongside `lib/std` and `lib/k1`. The rest of `lib/native` and `lib/x86` (machine-code semantics, compiler proofs, and concrete binary certificates) still rests on `k1-arena` alone ([`docs/trust-base.md`](../trust-base.md#the-two-kernels)).

### What stalled `crates/k1` on ELF proofs (and what still stalls full `native`/`x86`)

Reading [`crates/k1/src/reduce.rs`](../../crates/k1/src/reduce.rs), [`expr.rs`](../../crates/k1/src/expr.rs), and [`nesting.rs`](../../crates/k1/src/nesting.rs) pinpoints the exact bottlenecks:

1. **Billion-scale unary `Nat` comparisons and `divmod` forced by `Refl()`.** `k1` reduces `ElimNat` by counting down one `pred()` at a time, and `Nat::divmod` is exponential under call-by-name. Previously, `Refl()` drove `same(0x464c457f, 0x464c457f)` (`1.18 × 10⁹` steps), `same(0x6474e551, 0x6474e551)` (`1.69 × 10⁹` steps), `div(0x7f, 256)`, nested `align_up`/`divmod` in struct layout rewrites, and `le_of_leb(pow(2, 47), pow(2, 64), Refl())`.
2. **Call-by-name without sharing.** `sub` duplicates substituted terms across every occurrence. (The `Fuel::levels` universe-copying bottleneck from `issues/small-kernel-copies-bodies-with-a-universe.md` is now fixed via `univ_params` on `Data`.)
3. **Unpacked `BitVec` and `MAX_PENDING` eliminator frames.** Every `u8`/`u64` is a spine of `BCons` constructors, so concrete byte-level evaluation (`Refl()` on encoded machine code) remains expensive in a unary substitution kernel. (`MAX_PENDING` in `reduce.rs` is now raised from `4096` to `262_144`, unblocking non-tail-recursive `Nat` chains like `BitVec::digit(4096)`.)

### Two-track plan (honoring trust-base Rule 5 and Question 101)

[Rule 5 of `docs/trust-base.md`](../trust-base.md#shortcuts-in-the-fast-kernel) and [Question 101](../questions.md) are deliberate and worth preserving: **the small reference kernel (`crates/k1`) must stay tiny and free of arithmetic, bitvector, call-by-need, and call-arg-before-unfold shortcuts.** Keeping `k1` substitution-based preserves architectural diversity against `k1-arena`, while the Lean-proved checker (`lean/k1`) already verifies the majority of `native` and `x86` declarations with proved-sound shortcuts.

#### Track 1: Proof-side wins without distorting ELF or C ABI definitions — **Done for ELF format, writers & C ABI**

1. **Generalized large wire constants and zero-beta unfolding:**
   - `e_ident[0..4]` is read as four bytes (matching `unsigned char e_ident[EI_NIDENT]` in the gABI), while `PT_GNU_STACK = 0x6474e551` remains a normal integer field. `header_read`, `header_starts`, `stack_first`, `segment_read`, `pair_second_step`, `tagged_union_layout`, and `tagged_union_sysv_return` generalize constants via `same_self` and unfold wrappers via `map_eq` / `cong_args` / singleton lemmas before applying rewrites, discharging midpoints in `O(1)` with zero distortion to the ELF or C ABI specs.
   - `object/linked.hthr` and `executable/begins.hthr` use `Nat::large_power(47, 64, Refl())` (`std::num::facts`), and `object/write.hthr` proves `sections_read` structurally via `Bytes::read_write_cstr` and `drop_cstr_next` over shared section-name constants (`symtab_name`, `text_name`, `strtab_name`, `stack_name`).
2. **Split structural theorems from concrete `Refl()` byte-evaluation tests:**
   - Structural format, writer, and C ABI modules (`object/{constants,format,write}`, `executable/format`, `c_abi/{types,layout,sysv}`) stay free of concrete byte-vector evaluation; concrete refusal and mutation suites live in leaf modules (`examples/{object,executable,c_abi}.hthr`).
3. **CI enforcement in `crates/k1`:**
   - `elf_format_in_the_small_kernel` in [`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) replays `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations.

#### Track 2: Rule-5-clean hygiene in `crates/k1` and an independent second fast checker

1. **Tiny, strictly Rule-5-clean hygiene in `crates/k1` — Done:**
   - Raised `MAX_PENDING` to `262_144` in [`reduce.rs`](../../crates/k1/src/reduce.rs) (already fuel-bounded per push).
   - Added `univ_params: bool` on `Data` in [`expr.rs`](../../crates/k1/src/expr.rs) so `Fuel::levels` skips universe-closed subterms without copying or breaking `Arc` sharing ([`small-kernel-copies-bodies-with-a-universe.md`](../../issues/small-kernel-copies-bodies-with-a-universe.md)), verified by `scripts/kernel-mutants`.
   - Kept `check.rs` small and recursive.
2. **Independent second fast checker for full ELF, `x86`, and `native` certificates *(next)*:**
   - Concrete compiled-binary certificates (`Refl()` over encoded x86 bytes and `Elf::written_file`) genuinely need fast word/byte evaluation. Independent verification comes from a **second fast kernel with a different implementation and trust root**:
     - **Self-hosted verified Heather kernel (`lib/k1/kernel/`):** compiled natively via `lib/native` into a standalone static ELF64 checker ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)), giving a proved-correct fast checker independent of `k1-arena`'s Rust code.
     - **Lean-proved checker (`lean/k1`):** accelerating the already proved-sound Lean checker ([`k1-lean-checker-too-slow.md`](../../issues/k1-lean-checker-too-slow.md)) for independent replay of `native` and `x86`.
   - Note the virtuous circle: compiling `lib/k1/kernel` into a fast standalone ELF64 executable directly exercises `.rodata`, recursion/stack probing, static PIE, and low-assumption Linux startup from §§3–5.

---

## 9. Order of work and open questions

### Sequence and status

1. **Done — Extract reusable `lib/std` primitives & tighten existing ELF specs (§2):** added `Option::guard`, `Nat::is_pow2`, `Nat::apart`, checked `List::slice`, `List::distinct_bit`, and reusable `std::data::bytes`; enforced `e_shoff` alignment & non-overlap, `sh_addralign` + alignment in `Elf::Linked` (with 64-byte padding in `call_of`), `Rights::Sound` + pairwise section disjointness in `Elf::Linked`, `.strtab[0] == 0`, non-empty global symbols in loaded sections, strict `sh_link`/`sh_info`/`sh_entsize`, `e_entry` in a `May::run` segment, `PT_GNU_STACK` zero fields, named constants (`object/constants.hthr`), and `examples/executable.hthr` negative/mutation proofs.
2. **Done — Make ELF format and C ABI modules `k1`-replayable (§8):** applied the zero-distortion generalized-literal `same_self` / `cong_args` proof pattern, structural `sections_read`, and `Nat::large_power`; landed Rule-5-clean `k1` hygiene (`MAX_PENDING`, `univ_params`, verified via `scripts/kernel-mutants`); added `elf_format_in_the_small_kernel` to `library.rs` replaying ELF format/writers and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations.
3. **Done (C99 `.h`) — Move `.h` generation into Heather and prove C ABI soundness (§6):** fixed `compile.rs`'s `id + i` type-alias bug via `Elaborated::constructors_of`, built `lib/native/object/header.hthr` and `lib/native/c_abi/{types,layout,sysv,sound}.hthr`, wired `compile.rs` to emit `.h` headers and prove `header_right`/`header_valid`/`header_abi_sound` in every `proof.hthr`, and retired `c_header.rs`. (Rust `extern "C"` bindings follow under item 8.)
4. **In progress — Harden loader portability (§5):** **Done:** `argc == 0` (`LastText::code`, `Arguments`, `Linux::Begins`, plus real `execve(bin, {NULL}, envp)` test) and removing `stack.low >= 2^46` (via `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh` + dynamic `ClearGiven` + `world_goes.hthr`). **Next:** page-align the first `PT_LOAD` so headers are `PF_R` rather than `PF_R|PF_X`, port stack probing + `--stack segment`, and move executables to static PIE (`ET_DYN`).
5. **Separate `.rodata`/`.data`/`.bss` and add minimal `SHT_RELA` (§3A):** get constant tables out of `RX` `.text`, add per-section `R`/`RX`/`RW` permissions to `Elf::Linked`, and unblock external C calls and multi-`.o` linking.
6. **Unify `heather run` onto `Standalone` (§4 & §6):** once recursion works in `Standalone`, synthesize a proved `fn main` for `heather run f args…`, moving CLI I/O out of Rust and retiring the `lib/native/executable/` harness.
7. **Split general ELF64 parsing from semantic filters & import permissive test suites (§3B & §7):** widen the parser for foreign GCC/Clang/`rustc` binaries, vendor permissive fixtures (`llvm-readobj`/`yaml2obj`, `LinkSem`, `object`, `goblin`, `mold`, Corkami) under `vendor/elf-tests/`, and compile `Elf::read`/`Elf::read_program` natively to hillclimb coverage in milliseconds.
8. **Parameterize by ISA & add debug/packaging (§3A):** generalize `e_machine`, endianness, and page size for [ARM](arm-design.md); add `.eh_frame`, DWARF `.debug_line`, `.a` archives, Rust `extern "C"` bindings, and `PT_NOTE` System Contract / proof receipts.

### Open questions

1. **Page-aligned `PF_R` header segment vs. minimal binary size.** Splitting the ELF header into a `PF_R` page at `0x400000` and starting `PF_R | PF_X` code at `0x401000` removes executable headers and satisfies strict loaders, at the cost of ~4 KiB of file size on tiny programs like `hello`. *Recommended:* make page-separated `PF_R` / `PF_R|PF_X` the default (security and loader portability outweigh 4 KiB).
2. **`SIGPIPE` default in `Standalone` programs.** Should `_start` ignore `SIGPIPE` by default (like Rust and Go binaries, so broken pipes become `Result::Err`) or leave the kernel default (matching C/POSIX utilities like `yes` and `cat`)? *Recommended:* expose a per-program choice or default to `SIG_IGN` when `main` returns `Result` and document it in the binary's System Contract.
