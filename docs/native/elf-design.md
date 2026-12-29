# ELF object files and executables

Status: **overview of what is built, plus design for what comes next (2026-12-29).** Everything in [What we have today](#1-what-we-have-today) is checked in `lib/native` and `lib/x86` and used by `heather build` and `heather run`. Everything after that is a roadmap for remaining compilation features, unifying the two executable paths, further loader portability, closing the remaining `heather run` Rust trust gap, expanding external ELF hillclimbing, and independent replay.

## In short

- **What works today.** Heather formalizes ELF64 for x86-64 on top of reusable `std` primitives ([`std::data::bytes`](../../lib/std/data/bytes.hthr), [`std::num::pow2`](../../lib/std/num/pow2.hthr), [`std::num::span`](../../lib/std/num/span.hthr)) and named gABI constants ([`object/constants.hthr`](../../lib/native/object/constants.hthr)) across three specification-as-reader modules:
  1. [`Elf::Raw::parse_elf`](../../lib/native/elf/parse.hthr) — a general structural ELF64 parser accepting foreign GCC/Clang/`rustc`/Go/OpenBSD/AArch64/RISC-V binaries alongside a native-compiled x86-64 validator (`validate_elf64_u64`) proved sound and complete against `parse_elf` (`validate_elf64_u64_iff` in [`lib/native/elf/sound.hthr`](../../lib/native/elf/sound.hthr)),
  2. [`Elf::read`](../../lib/native/object/format.hthr) — the relocatable object spec (`ET_REL`) supporting `.text`, `.rodata`, `.data`, `SHT_NOBITS` `.bss`, `STT_SECTION`/`SHN_UNDEF` symbols, and x86-64 `SHT_RELA` (`R_X86_64_64`, `R_X86_64_PC32`, `R_X86_64_PLT32`), and
  3. [`Elf::read_program`](../../lib/native/executable/format.hthr) — the static Linux executable spec (`ET_EXEC`, no linker), paired with page-separated `Elf::separated_file` / `Elf::separated_program_file` emitting a `PF_R` header page at `0x400000` and page-aligned `PF_R | PF_X` code at `0x401000`.
  Writers are untrusted and proved to round-trip (`object_reads`, `object_extended_reads`, `written_reads`, `program_reads`, `separated_reads`, `separated_program_reads`). Linker and OS loader behavior are explicit hypothesis records (`Elf::Linked` — with `Rights::Sound`, per-section `RX`/`R`/`RW` rights, `Patched` relocation semantics, `sh_addralign` alignment, and pairwise section disjointness — plus `Elf::Started` and `Linux::Begins`) with non-vacuity proofs (`can_be_linked`, `can_be_linked_extended`, `can_be_started`, [`Started`](../../lib/x86/Thread/Programs/Started.hthr)). C99 `.h` header emission and System V AMD64 ABI soundness are proved inside Heather ([`object/header.hthr`](../../lib/native/object/header.hthr), `lib/native/c_abi/`). Negative/mutation test suites ([`examples/object.hthr`](../../lib/native/examples/object.hthr), [`examples/executable.hthr`](../../lib/native/examples/executable.hthr), [`examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr), [`examples/elf_parse.hthr`](../../lib/native/examples/elf_parse.hthr)), a 48-fixture permissively licensed external ELF64 corpus ([`vendor/elf-tests/`](../../vendor/elf-tests/README.md)), and 100% small-kernel `crates/k1` replay (`elf_format_in_the_small_kernel`) are in place. The legacy pre-K1 fixed-template byte array style (`docs/native/compiler-theorem.md@legacy-final-2026-12`, `StaticElf64Image`, and `wave4/{elf64,k0_5_elf}.hthr`) is gone.
- **All §2 correctness items done.** All nine targeted soundness and precision fixes in [§2](#2-correctness-improvements-to-the-current-formalization) are landed, including per-section `RX`/`R`/`RW` rights and relocation patching in `Elf::Linked`.
- **Two axes of features.** *For compilation:* `.rodata`/`.data`/`.bss` (`SHT_NOBITS`) and minimal x86-64 `SHT_RELA` (`R_X86_64_64`/`PC32`/`PLT32`) + `SHN_UNDEF` are now formalized, proved (`object_extended_reads`, `can_be_linked_extended`), and link-tested against real `cc` (`-no-pie`, `-pie`, `-static`); wiring Heather's own codegen to emit constant tables into `.rodata` + `.rela.text`, ISA parameterization (`e_machine`, endianness, page size) for [ARM](arm-design.md), static PIE (`ET_DYN`), `.eh_frame`/DWARF debug sections, `.a` archives, Rust bindings, and `PT_NOTE` metadata come next. *For comparing to and analyzing foreign code:* [`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr) splits general structural ELF64 parsing (`Elf::Raw`) from Heather's semantic filters (`Elf::read`/`Elf::read_program`), and validates real GCC/Clang/goblin/rust-elf/Go binaries natively in milliseconds.
- **Unify the two executable paths.** `heather run f args…` (`lib/native/executable/` specialized harness) and `heather build`/`run main.hthr` (`Standalone`, proving the full syscall trace through `exit_group`) should converge onto `Standalone` via a synthesized `fn main` once `Standalone` supports recursion. That removes the duplicated harness proofs, retires `Elf::Started`, lifts the 6-arg / 9-result / no-heap caps, moves Rust CLI I/O into proved Heather, and makes `heather run` binaries cacheable across arguments.
- **Minimize loader assumptions.** Closed fds 0/1/2 (`main_reserve.hthr`), `argc == 0` (`LastText::code`, `Arguments`, `Linux::Begins`), `stack.low >= 2^46` (via `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh` + dynamic `ClearGiven`), and non-page-aligned executable ELF headers (`Elf::separated_file` emitting a `PF_R` header page at `0x400000` and page-aligned `PF_R | PF_X` code at `0x401000`, with dynamic `PT_LOAD` parsing in [`start.rs`](../../crates/k1-cli/src/run/start.rs)) are now eliminated. Remaining loader assumptions: fixed `ET_EXEC` virtual addresses (`0x400000`, `0x1_0000_0000`) and pre-mapped `stack.below`, to be addressed by stack probing / `--stack segment`, static PIE (`ET_DYN`), and a printed + `PT_NOTE` System Contract.
- **Close the Rust trust gaps.** C99 `.h` header generation and ABI soundness are inside Heather (`c_header.rs` deleted; [`compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) emits `.h` via [`Native::Header::emit_contents_header`](../../lib/native/object/header.hthr) and certifies `header_right`, `header_valid`, and `header_abi_sound` against [`lib/native/c_abi/sound.hthr`](../../lib/native/c_abi/sound.hthr)). [`start.rs`](../../crates/k1-cli/src/run/start.rs) no longer hardcodes `HEADERS = 232` (it reads ELF64 `PT_LOAD` program headers dynamically). Remaining work: move `heather run` CLI I/O ([`run.rs`](../../crates/k1-cli/src/run.rs) + [`start.rs`](../../crates/k1-cli/src/run/start.rs)) into synthesized `Standalone` `main`, and add verified Rust `extern "C"` bindings.
- **Hillclimb against permissive external ELF suites.** [`vendor/elf-tests/`](../../vendor/elf-tests/README.md) now vendors 48 permissively licensed ELF64 fixtures (`m4b/goblin` MIT, `cole14/rust-elf` MIT/Apache-2.0, `golang/go` BSD-3-Clause, plus 31 deterministic valid/malformed edge cases covering all 15 error codes). [`crates/k1-cli/tests/elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs) compiles `Elf::Raw::validate_elf64_u64` via `heather build` into a proved x86-64 `.o` and runs it across all 48 fixtures, 10 live GCC/Clang binaries (`-c`/`-no-pie`/`-pie`/`-static`/`-s`), and `heather` itself in milliseconds.
- **Independent checking (`k1` and a second fast checker).** `crates/k1` now replays `native/elf/parse`, `native/object/{constants,format,write}` (including `object_extended_reads`), `native/executable/format` (including `separated_reads`), and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations in CI (`elf_format_in_the_small_kernel` in [`library.rs`](../../crates/k1-cli/tests/library.rs)), using the zero-distortion `same_self` / `cong_args` / generalized-address proof pattern and Rule-5-clean `k1` hygiene (`MAX_PENDING = 262_144`, universe-closed `Fuel::levels` short-circuit). A compiled verified Heather kernel ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)) or faster Lean checker still closes the single-fast-kernel gap for full machine-code and compiled-binary certificates.

---

## 1. What we have today

### Design principle: specification-as-reader

The current formalization replaces the pre-K1 fixed-template `StaticElf64Image` approach (where a writer stamped lengths into a hardcoded 232-byte header and theorems talked only about that template). Instead, the ELF format is defined by **partial specification parsers**:

| Role | General ELF64 (`Elf::Raw`) | Relocatable objects (`.o`) | Static executables | Trusted? |
| --- | --- | --- | --- | --- |
| **Format specification** | [`Elf::Raw::parse_elf`](../../lib/native/elf/parse.hthr) | [`Elf::read`](../../lib/native/object/format.hthr) | [`Elf::read_program`](../../lib/native/executable/format.hthr) | **Yes** — defines what a file means |
| **Untrusted writer** | `write_header` (`parse_write_header`) | [`Elf::object`](../../lib/native/object/write.hthr), [`Elf::object_extended`](../../lib/native/object/write.hthr) | [`Elf::separated_file`](../../lib/native/executable/format.hthr), `Elf::call_file`, `Standalone::elf` (plus compact `written_file` for `Files.hthr`) | **No** — proved to round-trip (`object_reads`, `object_extended_reads`, `separated_reads`, `written_reads`) |
| **Loader assumption** | — (structural parser) | [`Elf::Linked`](../../lib/native/object/linked.hthr) | [`Elf::Started`](../../lib/native/executable/started.hthr) and [`Linux::Begins`](../../lib/x86/Thread/Start.hthr) | **Yes** — explicit hypothesis in end-to-end theorems |
| **Non-vacuity proof** | `parse_elf_*` + [`examples/elf_parse.hthr`](../../lib/native/examples/elf_parse.hthr) | `can_be_linked`, `can_be_linked_extended` ([`linked.hthr`](../../lib/native/object/linked.hthr)) | `can_be_started` ([`starts.hthr`](../../lib/native/executable/starts.hthr)), [`Started`](../../lib/x86/Thread/Programs/Started.hthr) | Proves the loader hypothesis is satisfiable |
| **Bridge to `Linux::Begins`** | — | — | [`Elf::Started::of`](../../lib/x86/Thread/Programs/Files.hthr) | Proves `Elf::Started` follows from `Linux::Begins` |
| **End-to-end theorem** | `validate_elf64_u64_iff` ([`elf/sound.hthr`](../../lib/native/elf/sound.hthr)) | [`Elf::Exported`](../../lib/native/object/exported.hthr), [`HeaderAbiSound`](../../lib/native/c_abi/sound.hthr) | [`Elf::Runs`](../../lib/native/executable/runs.hthr), [`Standalone::Made`](../../lib/native/whole.hthr), [`MadeSo`](../../lib/native/promised.hthr) | Checked by the kernel before bytes are written |

Because `Elf::Raw::parse_elf`, `Elf::read`, and `Elf::read_program` know nothing of the writers, the writer and reader cannot silently agree on a private broken layout. Anything not yet formally modeled by `Elf::read` / `Elf::read_program` (dynamic linking, unsupported relocation types, unknown loaded section/segment types) is rejected with `None`.

### Module map

| Area | Files | Responsibility |
| --- | --- | --- |
| **Reusable binary & arithmetic primitives** | [`lib/std/data/bytes.hthr`](../../lib/std/data/bytes.hthr), [`lib/std/num/pow2.hthr`](../../lib/std/num/pow2.hthr), [`lib/std/num/span.hthr`](../../lib/std/num/span.hthr) | Generic little-endian `Bytes` integer/row/table/C-string codec with proved round-trips, `Nat::is_pow2`, and non-overlapping `Nat::apart` spans |
| **General ELF64 parser & corpus** | [`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr), [`lib/native/elf/sound.hthr`](../../lib/native/elf/sound.hthr), [`lib/native/examples/elf_parse.hthr`](../../lib/native/examples/elf_parse.hthr), [`vendor/elf-tests/`](../../vendor/elf-tests/README.md) | Pure structural ELF64 parser (`Elf::Raw::parse_elf`, 100% `crates/k1`-replayed), native-compilable `validate_elf64_u64` proved sound & complete against `parse_elf` (`validate_elf64_u64_iff`), 48 permissively licensed external + malformed fixtures, and [`elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs) hillclimbing harness |
| **Relocatable `.o` format & writers** | `lib/native/object/{constants,format,write}.hthr` | Named ELF64 gABI constants and row schemas (including `[8, 4, 4, 8]` `rela_widths`), `Elf::read` (`.text`/`.rodata`/`.data`/`SHT_NOBITS` `.bss`, `STT_SECTION`/`SHN_UNDEF`, `SHT_RELA` `R_X86_64_{64,PC32,PLT32}`), `Elf::object`, `Elf::object_extended`, `object_reads`, `object_extended_reads` (100% `crates/k1`-replayed) |
| **Relocatable `.o` semantics, headers & guards** | `lib/native/object/{linked,placed,exported,guarded,header,program,outcome}.hthr` | `Elf::Loaded`, `ReadOnlySection`, `WritableSection`, `Patched` relocation patching, `Elf::Linked` (`Rights::Sound`, per-section `RX`/`R`/`RW` rights, alignment, disjointness), `can_be_linked`, `can_be_linked_extended`, multi-routine layout (`placed`), `Elf::Exported`, precondition/aliasing guard stubs (`ud2` on failure), C99 header emission and structural soundness ([`header.hthr`](../../lib/native/object/header.hthr)), CLI proof hooks (`outcome`), plus negative/mutation controls in [`examples/object.hthr`](../../lib/native/examples/object.hthr) |
| **C99 & System V AMD64 ABI model** | `lib/native/c_abi/{types,layout,sysv,sound}.hthr`, [`lib/native/examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr) | Typed C99 ABI AST and printer, ISO C99 §6.7.2.1 struct/union layout, System V AMD64 psABI §3.2.3 parameter/return classification (100% `crates/k1`-replayed), and end-to-end `HeaderAbiSound` proving every emitted `.h` declaration lowers to `Native::plain_convention` |
| **Executable format** | [`lib/native/executable/format.hthr`](../../lib/native/executable/format.hthr) | `Elf::May`, `Elf::Segment`, `Elf::Stored` (BSS zero-fill via `with_zeros`), `Elf::Program`, `Elf::read_program`, page-separated `Elf::separated_file` / `separated_program_file` (`PF_R` header at `0x400000` + page-aligned segments) and compact `written_file`, `separated_reads`, `written_reads`, `program_reads` (100% `crates/k1`-replayed), plus negative/mutation controls in [`examples/executable.hthr`](../../lib/native/examples/executable.hthr) |
| **Single-function `heather run` harness** | `lib/native/executable/{started,starts,arguments,start,program,called,answer,begins,runs,outcome}.hthr` | `Elf::Started`, `can_be_started`, 3-segment page-separated wrapper binary (`PF_R` headers at `0x400000`, `PF_R\|PF_W` arg/result page at `0x401000`, `PF_R\|PF_X` stub at `0x1_0000_0000` with 64-byte `.text` alignment padding calling the routine then `write(1, …)`), `Elf::Runs` stopping at `write` |
| **Whole-program `fn main` (`Standalone`)** | `lib/native/{whole,promised}.hthr`, `lib/native/machine/main.hthr`, `lib/native/machine/main/{elf,fds,frame,linux,room}.hthr`, [`lib/native/machine/world_goes.hthr`](../../lib/native/machine/world_goes.hthr) | `Standalone::Made` / `MadeSo`, `PF_R` header segment at `0x400000` + `PF_R\|PF_X` code at `0x401000` + 0..2 BSS `Stored` segments, `_start` prologue (`main_reserve.hthr` for fd 0/1/2 + `argc >= 0` `LastText` / `argv` setup + call + `exit_group`), dynamic `MAP_FIXED_NOREPLACE` `Growing` heap OOM semantics |
| **ELF → x86/Linux bridge** | `lib/x86/Thread/{Image,Start,Linux,Proceeds,WholeRun,Programs/Files}.hthr` | `Image::of` (`Elf::Program → Image`), `Elf::Is`, `Linux::Begins` (arbitrary stack location and `argc >= 0`), `Process`, `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh`, `Elf::Started::of` proving `Elf::Started` from `Linux::Begins` |

### What `Elf::read` accepts today (`ET_REL`)

[`lib/native/object/format.hthr`](../../lib/native/object/format.hthr) accepts ELF64, little-endian, version 1, System V (`EI_MAG0..EI_MAG3` as 4 bytes `0x7f, 'E', 'L', 'F'`, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`, `EI_OSABI = 0`, `EI_ABIVERSION = 0`, 7 zero pad bytes), `ET_REL` (`1`), `EM_X86_64` (`62`), `e_entry = 0`, `e_phoff = 0`, `e_shoff >= 64` with `e_shoff % 8 == 0` and `e_shoff + e_shnum * 64 <= file.len()`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 0`, `e_phnum = 0`, `e_shentsize = 64`:

- Section 0 must be all zeros (`SHT_NULL`). Remaining sections must have `sh_addr = 0`, valid `sh_addralign` (`0` or a power of 2, stored on `Section.align`), `sh_type ∈ {SHT_PROGBITS(1), SHT_SYMTAB(2), SHT_STRTAB(3), SHT_RELA(4), SHT_NOBITS(8)}`, and `sh_flags ∈ {0 (Use::none), SHF_ALLOC(2, Use::rodata), SHF_ALLOC|SHF_WRITE(3, Use::data), SHF_ALLOC|SHF_EXECINSTR(6, Use::code)}` (W^X flags `5`/`7` refused). Non-`SHT_SYMTAB`/non-`SHT_RELA` sections must have zero `sh_link`/`sh_info`/`sh_entsize`. Non-`SHT_NOBITS` sections occupy strictly ascending non-overlapping file ranges starting at offset `>= 64` and disjoint (`Nat::apart`) from the section header table; `SHT_NOBITS` sections must be `Use::data` and take 0 file bytes (`Section.zeros = sh_size`).
- Exactly one `SHT_SYMTAB` section (`sh_entsize = 24`, byte length divisible by 24), with all-zero symbol 0 and `sh_link` pointing to a `SHT_STRTAB` section whose byte 0 is `\0` (`.strtab[0] == 0`).
- `sh_info >= 1` splits local symbols (`Object::inside`: `STT_OBJECT`, `STT_FUNC`, or `STT_SECTION` pointing to a loaded section with empty name and zero value/size) from global symbols (`Object::symbols`: `STT_NOTYPE`, `STT_OBJECT`, `STT_FUNC`). Every symbol must have default visibility (`st_other = 0`). Defined symbols (`section > 0`) must fit inside their section (`st_value + st_size <= section.size()`) and global defined symbols must have non-empty names in a loaded section; undefined global symbols (`SHN_UNDEF = 0`) must have non-empty names and zero value/size.
- Global symbol names must be pairwise distinct (`all_differ`, backed by `List::distinct_bit`). Local symbols (`Object::inside`) are exposed for debuggers, profilers, and section-relative relocations (`STT_SECTION`).
- Every `SHT_RELA` section must have `Use::none`, `sh_entsize = 24`, `sh_link = symtab_index`, `sh_info` targeting a unique loaded non-`SHT_NOBITS` section, and entries decoded via `rela_widths = [8, 4, 4, 8]` with `r_type ∈ {R_X86_64_64(1), R_X86_64_PC32(2), R_X86_64_PLT32(4)}`, `1 <= r_sym <= total_syms`, in-bounds `r_offset + width <= target.content.len()`, and pairwise disjoint relocation slots (`Nat::apart`).

Two writers target `Elf::read`:
1. **`Elf::object`** emits four zero-relocation sections (`.symtab`, 64-byte-aligned `.text`, `.strtab`, `.note.GNU-stack`) used by `heather build` today (`object_reads`).
2. **`Elf::object_extended`** emits an 8-section relocatable object (`.symtab` with local `STT_SECTION` entries + `SHN_UNDEF` externs, `.text` `AX` align 64, `.rodata` `A` align 16, `.data` `WA` align 8, `.bss` `SHT_NOBITS` `WA` align 8 taking 0 disk bytes, `.rela.text` `SHT_RELA`, `.strtab`, `.note.GNU-stack`), proved via `object_extended_reads` and `can_be_linked_extended`.

### What `Elf::read_program` accepts today (`ET_EXEC`)

[`lib/native/executable/format.hthr`](../../lib/native/executable/format.hthr) accepts only ELF64, little-endian, version 1, System V (`e_ident[0..4]` as 4 magic bytes), `ET_EXEC` (`2`), `EM_X86_64` (`62`), `e_phoff = 64`, `e_shoff = 0`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 56`, `e_phnum <= 1000`, `e_shentsize = 0`, `e_shnum = 0`, `e_shstrndx = 0`:

- Program header 0 must be `PT_GNU_STACK` (`0x6474e551`) with `p_flags = PF_R|PF_W` (`6`) and all six unused fields (`p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`) equal to `0`.
- Every remaining program header must be `PT_LOAD` (`1`) with `p_filesz <= p_memsz`, `p_align = 4096`, `p_flags ∈ {PF_R(4), PF_R|PF_X(5), PF_R|PF_W(6)}` (no `RWX`), and `well_placed`:
  - `p_offset % 4096 == p_vaddr % 4096`,
  - strictly ascending, page-disjoint virtual ranges (`next_page(end) <= p_vaddr / 4096`),
  - `65536 <= p_vaddr`, and `p_vaddr + p_memsz + 4096 <= 2^47`.
- `e_entry` must fall inside an executable (`May::run`) segment (`s.address <= e_entry < s.address + s.content.len()`, checked via `Stored::size` in `can_store` / `can_store_separated` so large BSS tails are never materialized).
- Segments with `p_filesz < p_memsz` represent zero-filled tails (BSS) via `Stored` and `with_zeros`.

Both compiled executable writers now use **`Elf::separated_file` / `Elf::separated_program_file`** (emitting a `PF_R` header segment at `0x400000` with `p_offset = 0`, followed by 4 KiB page-aligned `PT_LOAD` segments so headers and data buffers are never mapped executable or writable):

1. **`heather run f args…` (`Elf::call_file`):** 3 `PT_LOAD` segments — `PF_R` headers at `0x400000` (`p_offset = 0`), `PF_R|PF_W` data at `0x401000` (`p_offset = 0x1000`, 72-byte capture area for up to 9 return words + serialized arguments), and `PF_R|PF_X` code at `0x1_0000_0000` (`p_offset = align_page(0x1000 + data.len())`, sets up registers, pads to a 64-byte boundary before `.text`, calls `f`, stores results, invokes `write(1, …)` then `exit_group(0)`). The theorem `Elf::Runs` stops *at* the `write` syscall.
2. **`heather build`/`run main.hthr` (`Standalone`):** `PF_R` headers at `0x400000` (`p_offset = 0`), `PF_R|PF_X` code at constant `main_start = 0x401000` (`p_offset = 0x1000`), plus 0..2 `PF_R|PF_W` BSS `Stored` segments (`p_filesz = 0`, adding 0 bytes on disk) for I/O buffers (`room_part` in [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr)). The theorem `Standalone::Made` (or `MadeSo` for `RoomVec`/`Growing` programs) proves the full syscall trace against `Process` + `Linux::Begins` through `exit_group`. *(Compact `written_file` remains available for the small hand-written x86 toy proofs in [`Files.hthr`](../../lib/x86/Thread/Programs/Files.hthr).)*

### Current test coverage

- [`crates/k1-cli/tests/objects.rs`](../../crates/k1-cli/tests/objects.rs) and [`separate_compilation.rs`](../../crates/k1-cli/tests/separate_compilation.rs): compile object files, link against C/C++ callers with `cc`/`c++` (and up to four linkers where installed: `ld.bfd`, `ld.gold`, `lld`, `mold`), compare results against C reference implementations, test type-alias constructor names in `.h` headers, verify `header_right`/`header_valid`/`header_abi_sound` and byte-tamper rejection on both `fn file` and `fn header` in `proof.hthr`, verify `Elf::object_extended` `.rodata` + `.data` + `.bss` (`NOBITS`) + `.rela.text` (`R_X86_64_PC32`) via `readelf -S -r` and live `cc` `-no-pie`/`-pie`/`-static` linking, guard-failure `SIGILL`, empty/`NULL` buffers, and page-boundary buffers.
- [`crates/k1-cli/tests/executables.rs`](../../crates/k1-cli/tests/executables.rs), [`executables_with_files.rs`](../../crates/k1-cli/tests/executables_with_files.rs), and [`executables_with_memory.rs`](../../crates/k1-cli/tests/executables_with_memory.rs): build and execute standalone Linux binaries (`cat`, `wc`, `grep`, `last_first`, `primes`, full-disk and `broken pipe` error status, slow pipes, 3,000 arguments, 100 KB arguments, raw Linux `execve(bin, {NULL}, envp)` with `argc == 0`, closed fds 0/1/2, dynamic `Growing`/`RoomVec` heap OOM, and ELF64 program-header verification confirming `PF_R` headers at `0x400000` and `PF_R|PF_X` code at `0x401000` across 0/1/2-BSS binaries).
- [`crates/k1-cli/tests/elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs) and [`vendor/elf-tests/`](../../vendor/elf-tests/README.md): provenance and `readelf` oracle verification for 48 permissively licensed external + malformed ELF64 fixtures, plus native compilation of `Elf::Raw::validate_elf64_u64` via `heather build` and millisecond validation across all 48 fixtures, 10 live GCC/Clang binaries, and `heather` itself.
- [`lib/native/examples/object.hthr`](../../lib/native/examples/object.hthr), [`lib/native/examples/executable.hthr`](../../lib/native/examples/executable.hthr), [`lib/native/examples/c_abi.hthr`](../../lib/native/examples/c_abi.hthr), and [`lib/native/examples/elf_parse.hthr`](../../lib/native/examples/elf_parse.hthr): unit proofs that damaged object/executable/general-ELF files are rejected, `.rodata`/`.bss`/`SHT_RELA` and page-separated round-trips, mutation controls (`crossed_is_wrong`, `shifted_entry_is_not_tiny`), and C99/System V ABI negative controls.
- [`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) (`elf_format_in_the_small_kernel`): replays `native/elf/parse`, `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` through the small reference kernel `crates/k1` with zero unfinished declarations.

---

## 2. Correctness improvements to the current formalization

All nine targeted soundness, precision, and hygiene fixes to the existing specs are landed:

| # | Location | Status | Summary |
| --- | --- | --- | --- |
| 1 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read`) | **Done** | Enforces `e_shoff >= 64`, `e_shoff % 8 == 0`, `e_shoff + e_shnum * 64 <= file.len()`, and `Nat::apart` non-overlap between every non-`NOBITS` section payload and the section header table |
| 2 | [`object/format.hthr`](../../lib/native/object/format.hthr), [`linked.hthr`](../../lib/native/object/linked.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr) | **Done** | Validates `sh_addralign == 0 \|\| Nat::is_pow2(sh_addralign)`, stores `Section.align`, requires `s.align <= 1 ∨ place(k) % s.align == 0` in `Elf::Linked` for every loaded section, and pads `call_of` to a 64-byte boundary before `.text` |
| 3 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`names_in`, `read_symbol`) | **Done** | Requires `.strtab[0] == 0`, non-empty global symbol names, `part.use_.is_loaded()` for defined global symbols, plus validated `STT_SECTION` locals and `SHN_UNDEF` globals |
| 4 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read_part`) | **Done** | Requires `sh_link = 0`, `sh_info = 0`, and `sh_entsize = 0` on `SHT_PROGBITS`, `SHT_STRTAB`, and `SHT_NOBITS` (`valid_meta`), and strict `sh_link`/`sh_info`/`sh_entsize` on `SHT_SYMTAB` and `SHT_RELA` |
| 5 | [`object/linked.hthr`](../../lib/native/object/linked.hthr) (`Loaded`, `ReadOnlySection`, `WritableSection`, `Patched`, `Linked`) | **Done** | Enforces `Rights::Sound(own)`, per-section `RX`/`R`/`RW` rights across `.text`/`.rodata`/`.data`/`.bss`, relocation-patched code (`Patched`), alignment, and pairwise section disjointness (`apart`), with non-vacuity proofs `can_be_linked` and `can_be_linked_extended` |
| 6 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`read_program`) | **Done** | Enforces `entry_in_segments` (`e_entry` inside a `May::run` segment) and checks `entry_in_stored` via `Stored::size` in `can_store` / `can_store_separated` without materializing BSS tails |
| 7 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`after_stack`) | **Done** | Enforces all six unused `PT_GNU_STACK` fields (`p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`) are `0` via `Bytes::all_zero` |
| 8 | [`object/constants.hthr`](../../lib/native/object/constants.hthr) | **Done** | Extracted all ELF64 gABI constants (`EI_MAG0..EI_MAG3`, `ET_*`, `EM_X86_64`, `PT_*`, `PF_*`, `SHT_*`, `SHF_*`, `STB_*`, `STT_*`, `STV_DEFAULT`, `SHN_UNDEF`, `R_X86_64_*`) and row schemas (including `[8, 4, 4, 8]` `rela_widths`) into a shared module |
| 9 | [`lib/native/examples/executable.hthr`](../../lib/native/examples/executable.hthr) | **Done** | Added refusal theorems for malformed executables, page-separated `PF_R`/`PF_R\|PF_X`/BSS round-trips, and `shifted_entry_is_not_tiny` |

---

## 3. Missing fundamental features: compilation vs. comparing to foreign code

ELF serves two distinct purposes in Heather: **emitting** proved object files and executables from our own compiler, and **reading** foreign ELF files built by GCC, Clang, `rustc`, or hand-written assembly (for differential testing, code-size/speed comparisons, and verifying properties of foreign binaries as in [`foreign-binaries-survey.md`](../surveys/foreign-binaries-survey.md) and [`foreign-code-checked-properties.md`](../../issues/foreign-code-checked-properties.md)).

### A. Essential features for compilation

Ordered roughly by compiler dependency:

1. **Read-only, writable, and zero-initialized sections (`.rodata`, `.data`, `.bss`) — *Spec, writer & `Elf::Linked` done; compiler codegen migration next*.**
   - [`object/format.hthr`](../../lib/native/object/format.hthr), [`object/write.hthr`](../../lib/native/object/write.hthr) (`Elf::object_extended`), and [`object/linked.hthr`](../../lib/native/object/linked.hthr) (`ReadOnlySection`, `WritableSection`, `can_be_linked_extended`) now formalize and prove `Use::rodata` (`SHF_ALLOC`), `Use::data` (`SHF_ALLOC | SHF_WRITE`), and `Kind::nobits` (`SHT_NOBITS`, 0 disk bytes with `Section.zeros = sh_size`), verified against real `readelf -S` and `cc` (`-no-pie`, `-pie`, `-static`).
   - Next: wire Heather's compiler codegen (`placed.hthr` / `guarded.hthr` / `machine/main/elf.hthr`) to emit constant tables into `.rodata` + `.rela.text` (for `.o`) and a `PF_R` segment (sharing the header page at `0x400000` for small executables), removing constant data from executable pages and aligning with [`elf64-structured-image.md`](../../issues/elf64-structured-image.md).
2. **Relocations (`SHT_RELA`) and undefined symbols (`SHN_UNDEF`) — *Core x86-64 subset done; GOT/PIC & compiler wiring next*.**
   - [`object/format.hthr`](../../lib/native/object/format.hthr), [`object/write.hthr`](../../lib/native/object/write.hthr), and [`object/linked.hthr`](../../lib/native/object/linked.hthr) now support `SHT_RELA` (`R_X86_64_64`, `R_X86_64_PC32`, `R_X86_64_PLT32`, decoded directly via `[8, 4, 4, 8]` `rela_widths`), local `STT_SECTION` symbols, and global `SHN_UNDEF` externs, with explicit `Patched` / `FitsSigned32` semantics in `Elf::Linked` and `can_be_linked_extended`.
   - Next: add `R_X86_64_REX_GOTPCRELX` (42) when needed for shared-library PIC, and wire `SHT_RELA` + `SHN_UNDEF` into Heather's compiler for `.rodata` tables, multi-`.o` linking, and external C/Rust calls ([`c-functions-are-axioms.md`](../../issues/c-functions-are-axioms.md)).
3. **Target / ISA parameterization.**
   - [ARM](arm-design.md) (`EM_AARCH64 = 183`) and future targets (`EM_RISCV = 243`) share almost all of `object/format.hthr` and `executable/format.hthr`.
   - Parameterize `Header` / `Program` by an `Arch` record carrying `e_machine`, `EI_DATA` (endianness), `e_flags`, minimum/maximum page size (`4096` on x86-64, `4096`/`16384`/`65536` on ARM64 Linux — note `page = 4096` is currently hardcoded in `executable/format.hthr`), and ISA-specific relocation kinds.
4. **Static PIE (`ET_DYN` without `PT_INTERP`).**
   - Eliminates hardcoded load addresses (`0x400000`, `0x1_0000_0000`) and gives ASLR on modern Linux kernels without adding a dynamic linker. Because Heather's emitted `.text` is already RIP-relative and headers already live in a `PF_R` `PT_LOAD` at offset `0`, a single-bias static PIE (`PF_R` headers + `PF_R|PF_X` code + `PF_R|PF_W` BSS) needs zero dynamic relocations under standard Linux/gABI uniform load-bias relocation (or a tiny `_start` self-relocation loop over `R_X86_64_RELATIVE` if absolute pointers ever appear in data).
5. **Debug and unwind metadata (`.eh_frame` and DWARF `.debug_line` / `.debug_info`).**
   - Today `gdb` sees local function names (`Object::inside`), but has no source line numbers and must heuristically guess call stacks without `.eh_frame` (CFI).
   - Crucial property: DWARF debug sections are non-`SHF_ALLOC` (`Use::none`), and `.eh_frame` is read-only metadata never executed by Heather code. Letting `Elf::read` pass them through as opaque/typed metadata that `Elf::Linked` ignores adds zero trust surface to functional proofs while making debugging and profiling (`perf`, `gdb`, `lldb`) work properly. (For `.eh_frame`, a separate optional theorem can verify frame-offset accuracy against `frame.hthr`.)
6. **Packaging, notes, and ecosystem interop.**
   - **`PT_NOTE` / `SHT_NOTE`:** standard home for GNU build IDs (`NT_GNU_BUILD_ID`), Heather's printed System Contract metadata, and bundled proof receipts / hashes ([`certificates-bundled-with-a-binary.md`](../../issues/certificates-bundled-with-a-binary.md)).
   - **Static archives (`.a`):** standard `ar` format wrapping multiple proved `.o` files (needed for multi-module libraries shipped to C/Rust).
   - **Rust bindings:** emit `extern "C"` declarations and safe Rust wrappers (`&[u8]`, `&mut [u8]`) alongside C `.h` headers (restoring what the previous toolchain had in `legacy-final-2026-12:crates/cli/src/linked.rs`).
   - **Dynamic linking (later):** `PT_INTERP`, `PT_DYNAMIC`, `.dynsym`/`.dynstr`, `.gnu.hash`/`.hash`, `.got`/`.plt`, `PT_GNU_RELRO`, `ET_DYN` shared libraries (`.so`). Deferred until Heather programs call libc or ship `.so` plugins, because dynamic linkers (`ld-linux.so`, `musl`) add a large, complex loader surface.

### B. Essential features for comparing to and analyzing foreign code

Previously, `Elf::read` and `Elf::read_program` rejected almost every binary produced by GCC, Clang, or `rustc` because parsing was fused with the narrow semantic subset we prove about. **Wave 5 split general structural ELF64 parsing into [`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr) (`Elf::Raw::parse_elf`)**:

| Foreign ELF feature | Why GCC / Clang / `rustc` emit it | `Elf::Raw::parse_elf` | Strict `Elf::read` / `read_program` |
| --- | --- | --- | --- |
| `EI_OSABI` (`3` Linux, `9` FreeBSD, etc.) | GNU/OS extensions (`STT_GNU_IFUNC`, `STB_GNU_UNIQUE`) | **Accepted** (preserved in `Header`) | Rejected (`ELFOSABI_NONE` only) |
| `ET_DYN` / `ET_CORE` / arbitrary `e_machine` | PIE executables, `.so`, AArch64, RISC-V | **Accepted** | Rejected (`ET_REL` / `ET_EXEC` x86-64 only) |
| Section headers in executables (`e_shnum > 0`) | Present in unstripped and most stripped executables | **Accepted** (plus extended strides `>= 56`/`>= 64`) | Rejected (`e_shnum = 0`) |
| `PT_PHDR`, `PT_INTERP`, `PT_DYNAMIC`, `PT_NOTE`, `PT_TLS`, `PT_GNU_EH_FRAME`, `PT_GNU_RELRO`, `PT_GNU_PROPERTY` | Standard program headers in every toolchain binary | **Accepted** (with bounds checks) | Rejected (only `PT_GNU_STACK` at index 0 + `PT_LOAD`) |
| Arbitrary `PT_GNU_STACK` position or absence, arbitrary power-of-2 `p_align` | `ld`/`lld`/`mold` routinely place `PT_PHDR` first and use `0x1000`–`0x200000` alignment | **Accepted** (`has_nx_stack`, `wx_clean` queries) | Strict (`PT_GNU_STACK` at index 0, `p_align = 4096`) |
| `SHT_RELA`, `SHT_NOBITS` | Relocations and `.bss` | **Accepted** | **Accepted** (`R_X86_64_{64,PC32,PLT32}`, `SHT_NOBITS` `WA`) |
| `SHT_NOTE`, `SHT_GROUP`, `SHT_INIT_ARRAY`, `SHF_MERGE`, `SHF_COMPRESSED` | Standard toolchain sections | **Accepted** | Rejected until modeled |
| `STT_SECTION`, `STT_NOTYPE`, `SHN_UNDEF` | Relocations and external C calls | **Accepted** | **Accepted** in `Elf::read` |
| `STB_WEAK`, `STT_FILE`, `STV_HIDDEN`, `SHN_ABS`, `SHN_COMMON`, `SHN_XINDEX` | C++/Rust weak symbols and >65535 sections | **Accepted** at section-table level (`SHN_XINDEX` symbol-table decoding next) | Rejected until modeled |
| Unordered file offsets between sections, or `p_offset = 0` covering headers | Linkers lay out sections independently of index order | **Accepted** | `p_offset = 0` `PF_R` headers **accepted**; `read_parts` still requires ascending file offsets |

**Two-layer architecture (now established):**

1. **General ELF64 parser ([`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr)):** `Elf::Raw::parse_elf` (100% `crates/k1`-replayed) parses arbitrary little-endian ELF64 files while enforcing structural gABI invariants (magic, class, version, bounds, extended strides, `PT_LOAD` `p_filesz <= p_memsz` and `p_offset % p_align == p_vaddr % p_align`, power-of-2 alignment, non-`NOBITS` section bounds). Companion query helpers (`section_name`, `section_bytes`, `segment_bytes`, `has_nx_stack`, `wx_clean`) and a fast native-compiled x86-64 validator (`validate_elf64_u64`) run over real foreign binaries in milliseconds.
2. **Semantic filters (`Elf::read` / `Elf::read_program`):** Strict, auditable specs defining the exact subset whose runtime behavior `Elf::Linked` and `Linux::Begins` model today. (A next refinement step is expressing `Elf::read`/`Elf::read_program` directly as `Elf::Raw::parse_elf` plus explicit `Linkable`/`Startable` predicates and extending `Elf::Raw` with symbol/relocation/dynamic table decoders and `SHN_XINDEX`.)

---

## 4. Unifying `main` (`Standalone`) and single-function (`heather run`) executables

Today Heather maintains **two separate executable pipelines** sharing `executable/format.hthr` (both now using page-separated `Elf::separated_file` / `separated_program_file`):

| Dimension | `heather run f args…` (`lib/native/executable/`) | `heather build`/`run main.hthr` (`Standalone`) |
| --- | --- | --- |
| Modules | `lib/native/executable/` (excluding `format.hthr`) | `whole.hthr`, `promised.hthr`, `machine/main/` |
| Loader hypothesis | `Elf::Started` (proved from `Linux::Begins` via `Files.hthr`) | `Process` + `Linux::Begins` directly |
| Segments | 3 `PT_LOAD` (`PF_R` headers at `0x400000` + `PF_R\|PF_W` data at `0x401000` + `PF_R\|PF_X` code at `0x1_0000_0000`) | `PF_R` headers at `0x400000` + `PF_R\|PF_X` code at `0x401000` + 0..2 BSS `Stored` segments |
| Proof endpoint | Stops *at* `write(1, …)` (`Elf::Runs`) | Full syscall trace through `exit_group` (`Standalone::Made` / `MadeSo`) |
| Argument & result handling | Hardcoded into ELF data segment by unproved Rust (`run.rs`/`start.rs`); capped at ≤6 arg words, ≤9 result words, no heap | Proved `argv` reader + proved `Write` formatting + `RoomVec`/`Growing` heap |
| Binary caching across runs | Rebuilds & re-proves a new ELF whenever arguments change | Binary is independent of `args`, cached once per function |
| Recursion | Allowed (no fixed stack bound in theorem) | Currently refused (`no_recursion` — needs stack bound or probe) |
| Guard failure | `ud2` (`SIGILL`), interpreted by Rust | Can return a clean error message and exit status |

### Recommendation: unify onto `Standalone` in two stages

**Keep `executable/format.hthr` as the shared ELF64 format spec, and retire the specialized `lib/native/executable/` harness.**

**Stage 1 — Synthesize a proved `fn main` for `heather run f args…`.**
Instead of compiling a custom 3-segment register-dumping ELF with arguments baked into its data segment, `heather run f args…` generates a tiny Heather wrapper:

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
Once the harness files (`started`, `starts`, `arguments`, `start`, `program`, `called`, `answer`, `begins`, `runs`, `outcome`) are retired, reorganize the remaining format specs under `lib/native/elf/` (`parse`, `constants`, `object`, `executable`, `linked`) so shared ELF64 types live in one place rather than `executable/format.hthr` reaching into `object/format.hthr` and `object/write.hthr`.

---

## 5. Minimizing assumptions across weird loaders, kernels, and linkers

A binary proved under `Linux::Begins` or `Elf::Linked` is only as reliable as the assumptions those records place on the host environment. Real-world Linux kernels, older kernels, `qemu-x86_64`, gVisor, WSL1, FreeBSD Linuxulator, seccomp sandboxes, minimal unikernels, and alternative linkers routinely violate undocumented "usual Linux" habits.

Heather already has a strong model for how to handle host quirks: `Process` makes **zero** assumptions about initial GPR values beyond `RIP`/`RSP`, forces `cld` before string instructions, assumes `RCX`/`R11`/flags are clobbered by `SYSCALL`, and does **not** assume fds `0`, `1`, `2` are open at `execve` (discharging that with the proved 90-byte `main_reserve.hthr` prologue). Apply the exact same discipline to the remaining loader assumptions:

| Assumption today | Where it lives | What breaks it in the wild | How to eliminate or shrink it |
| --- | --- | --- | --- |
| **`stack.low >= 2^46`** | *Eliminated* ([`Start.hthr`](../../lib/x86/Thread/Start.hthr), [`Linux.hthr`](../../lib/x86/Thread/Linux.hthr), [`Proceeds.hthr`](../../lib/x86/Thread/Proceeds.hthr), [`later.hthr`](../../lib/native/machine/later.hthr)) | `qemu-x86_64`, gVisor, WSL1, FreeBSD Linuxulator, low-`mmap_base` / 39-bit VA kernels, sandboxes | **Done:** removed `Linux::Begins.high`, `later_range`, and `Native::Clear`. `Linux::Returned.fresh` models `MAP_FIXED_NOREPLACE`'s real non-overlap contract (`¬own.Owned(la)` on success), deriving heap/stack/image disjointness dynamically via `ClearGiven` (and handling any `-EEXIST` collision cleanly through `AllOrOutOfMemory`). Future enhancement: add hint-free `mmap(NULL, …)` fallback if a kernel actually places the stack inside `2^36..` |
| **Non-page-aligned first `PT_LOAD`** (`p_offset = 0xB0`/`0xE8`/`0x120`, `p_vaddr = 0x4000B0`/…) | *Eliminated* ([`executable/format.hthr`](../../lib/native/executable/format.hthr), [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr), [`whole.hthr`](../../lib/native/whole.hthr)) | Minimal ELF loaders that reject non-page-aligned `p_vaddr`; also caused Linux to map ELF headers as `RX` (or `RW`/`RX` data buffers in `heather run`) | **Done:** `Elf::separated_file` / `separated_program_file` places ELF header + phdrs in a `PF_R` segment (`p_offset = 0`, `p_vaddr = 0x400000`), starts `PF_R \| PF_X` code at constant `main_start = 0x401000` (`p_offset = 0x1000`), and aligns `heather run` data (`0x401000`) and text (`0x1_0000_0000`) on 4 KiB page boundaries. Verified in `executables.rs` across 0/1/2-BSS binaries |
| **Fixed `ET_EXEC` addresses** (`0x400000`, `0x1_0000_0000`, `0x1000_0000`) | [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr) | Loaders requiring PIE/ASLR, high `vm.mmap_min_addr`, custom containers/unikernels | Emit **static PIE (`ET_DYN`)**. Heather's code is already RIP-relative and headers already sit in a `PF_R` `PT_LOAD` at offset `0`; `Linux::Begins` then quantifies over any page-aligned load bias `base` chosen by the loader, with all `PT_LOAD` segments shifted by `base` |
| **Pre-mapped `stack.below`** (`program.room` bytes live below `RSP`) | `Linux::Begins.stack` ([`Start.hthr`](../../lib/x86/Thread/Start.hthr)) | Linux lazy stack growth (a single `sub rsp, N` with `N > 4096` can skip the guard page and `SIGSEGV`), tightened `ulimit -s`, non-growing stacks in emulators/sandboxes | Port the two proved stack providers from [`system-contract-design.md`](system-contract-design.md): (1) **page-touch probing** (`StackTouch`: touch one byte per 4 KiB page for frames > 4 KiB), and (2) optional **`--stack segment`** (put the entire fixed stack in a BSS `PT_LOAD` segment and switch `RSP` at `_start`, removing kernel stack-growth assumptions completely) |
| **`argc >= 1`** | *Eliminated* ([`Start.hthr`](../../lib/x86/Thread/Start.hthr), [`last_text.hthr`](../../lib/native/machine/last_text.hthr), [`arguments.hthr`](../../lib/native/arguments.hthr)) | Linux < 5.18, older QEMU user-mode, FreeBSD Linuxulator, or custom `execve(path, {NULL}, envp)` callers | **Done:** `LastText::code` skips the scan loop on `r9 == 0`, `Arguments::{count,name,words}` return `0`/`b""`/`[]` cleanly on `argc == 0`, `Linux::Begins` generalizes to arbitrary `Command.argv` (`argc >= 0`), and `a_program_runs_with_empty_argv_argc_zero` tests real Linux `execve(bin, {NULL}, envp)` |
| **Non-executable stack (`PT_GNU_STACK`)** | `Image::rights`, `after_stack` ([`executable/format.hthr`](../../lib/native/executable/format.hthr)) | Minimal kernels / non-Linux ELF loaders that ignore `PT_GNU_STACK` and leave the stack `RWX` | **Already minimal:** `Image::rights` setting `code = None` on the stack only restricts what our own thread may jump to (it does not assume hardware NX enforcement), while emitting `PT_GNU_STACK` (`PF_R \| PF_W`, zero sizes) gives defense-in-depth |
| **Default `SIGPIPE` termination** | [`outside-world-design.md` §14](../language/outside-world-design.md#14-what-machine-code-has-to-give), [`system-contract-design.md` §6](system-contract-design.md#6-signals) | Any pipe consumer closing early (`prog \| head -n 1`) kills the process unless `SIGPIPE` is ignored | **Decided (Q2):** keep kernel `SIG_DFL` default for plain CLI `Standalone` programs (matching POSIX/C filters without stderr spam or `execve`-inheritance traps), name `errno 32` (`broken pipe`) in [`Error::known`](../../lib/std/world/error.hthr) / [`Error::words`](../../lib/std/world/tell.hthr), allow opt-in / capability-driven `rt_sigaction(SIGPIPE, SIG_IGN)` when a program needs in-band broken-pipe handling, and declare the mode in the System Contract |
| **`p_align = 4096` hardcoded** | `executable/format.hthr` | 16 KiB / 64 KiB page systems (ARM64 Linux, Apple Silicon Linux VMs) | Parameterize segment alignment by target max page size (`4096` on x86-64, `65536` on AArch64) |
| **Linker diversity for `.o` files** | [`object/format.hthr`](../../lib/native/object/format.hthr), [`object/write.hthr`](../../lib/native/object/write.hthr) | Strict linkers (`ld.bfd`, `ld.gold`, `lld`, `mold`, musl/glibc static PIE) rejecting missing `.strtab[0] = 0`, invalid `sh_addralign`, or unexpected `.note.GNU-stack` flags | **Done** for items 1–5 of [§2](#2-correctness-improvements-to-the-current-formalization), `.note.GNU-stack`, and `.rodata`/`.data`/`.bss`/`SHT_RELA`, cross-tested across installed linkers and `-no-pie`/`-pie`/`-static` |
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

For single-function execution (`heather run f args…`), [`crates/k1-cli/src/run.rs`](../../crates/k1-cli/src/run.rs) and [`crates/k1-cli/src/run/start.rs`](../../crates/k1-cli/src/run/start.rs) still perform unproved Rust work on both sides of the binary (though `start.rs` now parses ELF64 `PT_LOAD` headers dynamically instead of hardcoding `HEADERS = 232`):

- parsing CLI text into `Native::Word` / byte buffers;
- reading raw bytes from the child's stdout after `Elf::Runs` ends at `write(1, …)`, chasing returned pointers into the dumped data segment via ELF64 `PT_LOAD` headers, interpreting `SIGILL` as precondition failure, and pretty-printing the result.

*(Separately, [`crates/k1-cli/src/processor/measure.rs`](../../crates/k1-cli/src/processor/measure.rs) writes a raw unverified ELF for hardware microbenchmarking in `heather processor`; that affects only optimization heuristics, never compiled user code or proofs.)*

### Staged TODO: finishing the remaining boundary

1. **Done (C99 `.h`) — Emit `.h` in Heather and prove against a formal C99/SysV ABI model:** [`lib/native/object/header.hthr`](../../lib/native/object/header.hthr) + `lib/native/c_abi/{types,layout,sysv,sound}.hthr` wired into [`compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) with `header_right`, `header_valid`, and `header_abi_sound` in every `proof.hthr`; `c_header.rs` retired.
2. **Next — Move `heather run` I/O into Heather via `Standalone` unification ([§4](#4-unifying-main-standalone-and-single-function-heather-run-executables)):** once `heather run f args…` synthesizes a `Standalone` `fn main`, CLI argument parsing, precondition reporting, result formatting, and stdout/stderr writes become ordinary Heather code proved through `exit_group`. Rust is reduced to spawning the checked binary and forwarding stdio/exit status.
3. **Future — Apply the same C-ABI pattern to Rust `extern "C"` + `#[repr(C)]` bindings:** emit safe Rust wrappers alongside `.h` headers and prove their `#[repr(C)]` layout and `extern "C"` signatures against `lib/native/c_abi/` while cross-checking with real `rustc` integration tests.

---

## 7. External ELF test suite for hillclimbing

A curated, permissively licensed external ELF64 test corpus is now vendored under [`vendor/elf-tests/`](../../vendor/elf-tests/README.md) with pinned upstream commits, verbatim license notices ([`LICENSE`](../../vendor/elf-tests/LICENSE)), a structured [`manifest.json`](../../vendor/elf-tests/manifest.json), and an automated hillclimbing test harness in [`crates/k1-cli/tests/elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs).

### Permissively licensed suites (vendored & planned)

*(GNU `binutils` and `elfutils` test suites are GPL/LGPL and are not vendored. All suites below are Apache-2.0, MIT, or BSD-2/3-Clause — compatible with Heather's existing `vendor/` practice, e.g. [`vendor/sequent-isa`](../../vendor/sequent-isa/README.md).)*

| Suite | Upstream source | License | Status & what it contributes |
| --- | --- | --- | --- |
| **`m4b/goblin`** | `m4b/goblin` (`tests/bins/elf/`) | MIT | **Vendored** (4 fixtures: ELF64 shared/exec + ELF32 negative control) |
| **`cole14/rust-elf`** | `cole14/rust-elf` (`tests/samples/`) | MIT / Apache-2.0 | **Vendored** (4 fixtures: x86-64, stripped `.so`, AArch64, RISC-V64) |
| **Go `debug/elf`** | `golang/go` (`src/debug/elf/testdata/`) | BSD-3-Clause | **Vendored** (9 fixtures: x86-64, AArch64, RISC-V64, OpenBSD `SHT_RELA`, `SHF_COMPRESSED`, plus ELF32 and big-endian negative controls) |
| **Deterministic edge cases** | [`generate_edge_cases.py`](../../vendor/elf-tests/generate_edge_cases.py) | MIT / Apache-2.0 | **Vendored** (7 valid corner cases + 24 malformed fixtures hitting all 15 error codes including `u64` wraparound traps) |
| **LLVM (`llvm-readobj`, `Object`, `lld`, `yaml2obj`)** | `llvm/llvm-project` (`llvm/test/tools/llvm-readobj/ELF/`, `lld/test/ELF/`) | Apache-2.0 WITH LLVM-exception | *Next:* add `yaml2obj`-derived corner cases as symbol/relocation/dynamic table parsing widens (`SHN_XINDEX`, `SHT_GROUP`, notes) |
| **REMS `LinkSem`** | `rems-project/linksem` | BSD-2-Clause | *Next:* cross-check gABI edge cases and formal semantics |
| **`gimli-rs/object` & `rui314/mold` & Corkami** | `gimli-rs/object`, `rui314/mold`, `corkami/pocs` | Apache-2.0 / MIT / BSD-3-Clause | *Next:* expand linker edge cases (`SHF_MERGE`, `.eh_frame`, DWARF, static PIE, weird loaders) |

### Native-compiled ELF validator dogfooding — **Working & proved end-to-end today**

[`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr) pairs the readable `List<u8>` / `ℕ` specification (`Elf::Raw::parse_elf`, 100% `crates/k1`-replayed) with a fast `u64`/`List<u8>` validator (`Elf::Raw::validate_elf64_u64`), and [`lib/native/elf/sound.hthr`](../../lib/native/elf/sound.hthr) proves them exact for every `< 2^64`-byte file (`validate_elf64_u64_iff`: `validate_elf64_u64(file) = ERR_OK ↔ Option::IsSome(parse_elf(file))`). [`crates/k1-cli/tests/elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs):

1. Verifies manifest/provenance metadata and cross-checks all 21 valid vendored fixtures against `readelf -h -l -S`.
2. Compiles `Elf::Raw::validate_elf64_u64` via `heather build` into a proved x86-64 object file (`elf_val.o`) + proved C99/SysV header (`elf_val.h`), links a `-std=c99 -Wall -Wextra -Werror` driver, and validates **all 48 vendored fixtures, 10 live `gcc`/`clang` binaries (`-c`, `-no-pie`, `-pie`, `-static`, `-s`), and `heather` itself** in tens of milliseconds — asserting exact agreement on all 16 status codes (`0` = valid, `1..=15` = specific structural errors).

As deeper ELF64 parsing (symbol tables, relocations, dynamic tables, `SHN_XINDEX`, `Elf::read` / `Elf::read_program` bridges) lands, the same compiled native harness scales cleanly to thousands of binaries.

---

## 8. Improving `k1` and independent replay

[`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) now replays the general ELF64 parser (`native/elf/parse`), the object format/writer proofs (`native/object/{constants,format,write}`, including `object_extended_reads`), the executable format/writer proofs (`native/executable/format`, including `separated_reads`), **and** the C99/System V AMD64 ABI layout and classification proofs (`native/c_abi/{types,layout,sysv}`) through the small reference kernel (`crates/k1`) with zero unfinished declarations (`elf_format_in_the_small_kernel`), alongside `lib/std` and `lib/k1`. The rest of `lib/native` and `lib/x86` (machine-code semantics, compiler proofs, and concrete binary certificates) still rests on `k1-arena` alone ([`docs/trust-base.md`](../trust-base.md#the-two-kernels)).

### What stalled `crates/k1` on ELF proofs (and what still stalls full `native`/`x86`)

Reading [`crates/k1/src/reduce.rs`](../../crates/k1/src/reduce.rs), [`expr.rs`](../../crates/k1/src/expr.rs), and [`nesting.rs`](../../crates/k1/src/nesting.rs) pinpoints the exact bottlenecks:

1. **Billion-scale unary `Nat` comparisons and `divmod` forced by `Refl()`.** `k1` reduces `ElimNat` by counting down one `pred()` at a time, and `Nat::divmod` is exponential under call-by-name. Previously, `Refl()` drove `Nat::eq_bool(0x464c457f, 0x464c457f)` (`1.18 × 10⁹` steps), `Nat::eq_bool(0x6474e551, 0x6474e551)` (`1.69 × 10⁹` steps), `well_placed(0, 0x40_0000, _, 0)` triggering `0 % 4096` / `4095 / 4096`, `r_info / 2^32`, nested `align_up`/`divmod` in struct layout rewrites, and `le_of_leb(2 ^ 47, 2 ^ 64, Refl())`.
2. **Call-by-name without sharing.** `sub` duplicates substituted terms across every occurrence. (The `Fuel::levels` universe-copying bottleneck from `issues/small-kernel-copies-bodies-with-a-universe.md` is now fixed via `univ_params` on `Data`.)
3. **Unpacked `BitVec` and `MAX_PENDING` eliminator frames.** Every `u8`/`u64` is a spine of `BCons` constructors, so concrete byte-level evaluation (`Refl()` on encoded machine code) remains expensive in a unary substitution kernel. (`MAX_PENDING` in `reduce.rs` is now raised from `4096` to `262_144`, unblocking non-tail-recursive `Nat` chains like `BitVec::digit(4096)`.)

### Two-track plan (honoring trust-base Rule 5 and Question 101)

[Rule 5 of `docs/trust-base.md`](../trust-base.md#shortcuts-in-the-fast-kernel) and [Question 101](../questions.md) are deliberate and worth preserving: **the small reference kernel (`crates/k1`) must stay tiny and free of arithmetic, bitvector, call-by-need, and call-arg-before-unfold shortcuts.** Keeping `k1` substitution-based preserves architectural diversity against `k1-arena`, while the Lean-proved checker (`lean/k1`) already verifies the majority of `native` and `x86` declarations with proved-sound shortcuts.

#### Track 1: Proof-side wins without distorting ELF or C ABI definitions — **Done for general ELF64, object/executable formats, writers & C ABI**

1. **Generalized large wire constants and zero-beta unfolding:**
   - `e_ident[0..4]` is read as four bytes (matching `unsigned char e_ident[EI_NIDENT]` in the gABI), `Elf64_Rela.r_info` is read directly as two adjacent little-endian 4-byte fields `[8, 4, 4, 8]` (avoiding `2^32` division/modulo), and `PT_GNU_STACK = 0x6474e551` remains a normal integer field. `header_read`, `header_starts`, `stack_first`, `segment_read`, `header_segment_read_at`, `separated_all_segments_at`, `parse_write_header`, `object_extended_reads`, `pair_second_step`, `tagged_union_layout`, and `tagged_union_sysv_return` generalize constants/addresses via `same_self` and free `ℕ` variables and unfold wrappers via `map_eq` / `cong_args` / singleton lemmas before applying rewrites, discharging midpoints in `O(1)` with zero distortion to the ELF or C ABI specs.
   - `object/linked.hthr` and `executable/begins.hthr` use `Nat::large_power(47, 64, Refl())` (`std::num::facts`), and `object/write.hthr` proves `sections_read` structurally via `Bytes::read_write_cstr` and `drop_cstr_next` over shared section-name constants.
2. **Split structural theorems from concrete `Refl()` byte-evaluation tests:**
   - Structural format, parser, writer, and C ABI modules (`elf/parse`, `object/{constants,format,write}`, `executable/format`, `c_abi/{types,layout,sysv}`) stay free of concrete byte-vector evaluation; concrete refusal and mutation suites live in leaf modules (`examples/{elf_parse,object,executable,c_abi}.hthr`).
3. **CI enforcement in `crates/k1`:**
   - `elf_format_in_the_small_kernel` in [`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) replays `native/elf/parse`, `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations.

#### Track 2: Rule-5-clean hygiene in `crates/k1` and an independent second fast checker

1. **Tiny, strictly Rule-5-clean hygiene in `crates/k1` — Done:**
   - Raised `MAX_PENDING` to `262_144` in [`reduce.rs`](../../crates/k1/src/reduce.rs) (already fuel-bounded per push).
   - Added `univ_params: bool` on `Data` in [`expr.rs`](../../crates/k1/src/expr.rs) so `Fuel::levels` skips universe-closed subterms without copying or breaking `Arc` sharing ([`small-kernel-copies-bodies-with-a-universe.md`](../../issues/small-kernel-copies-bodies-with-a-universe.md)), verified by `scripts/kernel-mutants`.
   - Kept `check.rs` small and recursive.
2. **Independent second fast checker for full ELF, `x86`, and `native` certificates *(next)*:**
   - Concrete compiled-binary certificates (`Refl()` over encoded x86 bytes and `Elf::separated_file`) genuinely need fast word/byte evaluation. Independent verification comes from a **second fast kernel with a different implementation and trust root**:
     - **Self-hosted verified Heather kernel (`lib/k1/kernel/`):** compiled natively via `lib/native` into a standalone static ELF64 checker ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)), giving a proved-correct fast checker independent of `k1-arena`'s Rust code.
     - **Lean-proved checker (`lean/k1`):** accelerating the already proved-sound Lean checker ([`k1-lean-checker-too-slow.md`](../../issues/k1-lean-checker-too-slow.md)) for independent replay of `native` and `x86`.
   - Note the virtuous circle: compiling `lib/k1/kernel` into a fast standalone ELF64 executable directly exercises `.rodata`, recursion/stack probing, static PIE, and low-assumption Linux startup from §§3–5.

---

## 9. Order of work and resolved decisions

### Sequence and status

1. **Done — Extract reusable `lib/std` primitives & tighten existing ELF specs (§2):** added `Option::guard`, `Nat::is_pow2`, `Nat::apart`, checked `List::slice`, `List::distinct_bit`, and reusable `std::data::bytes`; enforced `e_shoff` alignment & non-overlap, `sh_addralign` + alignment in `Elf::Linked` (with 64-byte padding in `call_of`), `Rights::Sound` + per-section `RX`/`R`/`RW` rights + pairwise section disjointness in `Elf::Linked`, `.strtab[0] == 0`, non-empty global symbols in loaded sections, strict `sh_link`/`sh_info`/`sh_entsize`, `e_entry` in a `May::run` segment, `PT_GNU_STACK` zero fields, named constants (`object/constants.hthr`), and `examples/executable.hthr` negative/mutation proofs.
2. **Done — Make ELF format, general parser, and C ABI modules `k1`-replayable (§8):** applied the zero-distortion generalized-literal `same_self` / `cong_args` proof pattern, structural `sections_read`, and `Nat::large_power`; landed Rule-5-clean `k1` hygiene (`MAX_PENDING`, `univ_params`, verified via `scripts/kernel-mutants`); `elf_format_in_the_small_kernel` in `library.rs` replays `native/elf/parse`, `native/object/{constants,format,write}`, `native/executable/format`, and `native/c_abi/{types,layout,sysv}` with zero unfinished declarations.
3. **Done (C99 `.h`) — Move `.h` generation into Heather and prove C ABI soundness (§6):** fixed `compile.rs`'s `id + i` type-alias bug via `Elaborated::constructors_of`, built `lib/native/object/header.hthr` and `lib/native/c_abi/{types,layout,sysv,sound}.hthr`, wired `compile.rs` to emit `.h` headers and prove `header_right`/`header_valid`/`header_abi_sound` in every `proof.hthr`, and retired `c_header.rs`. (Rust `extern "C"` bindings follow under item 8.)
4. **In progress — Harden loader portability (§5):** **Done:** `argc == 0` (`LastText::code`, `Arguments`, `Linux::Begins`, plus real `execve(bin, {NULL}, envp)` test), removing `stack.low >= 2^46` (via `MAP_FIXED_NOREPLACE` non-overlap in `Linux::Returned.fresh` + dynamic `ClearGiven` + `world_goes.hthr`), page-separating `PF_R` headers (`0x400000`) and `PF_R|PF_X` code (`0x401000`) across `Standalone` and `heather run` (with dynamic `PT_LOAD` parsing in `start.rs`), and naming `errno 32` (`broken pipe`). **Next:** port stack probing (`StackTouch`) + `--stack segment`, and move executables to static PIE (`ET_DYN`).
5. **In progress — Separate `.rodata`/`.data`/`.bss` and add minimal `SHT_RELA` (§3A):** **Done (ELF format, writer & `Elf::Linked`):** formalized `Use::rodata`, `Use::data`, `SHT_NOBITS` `.bss`, `STT_SECTION`/`SHN_UNDEF`, `SHT_RELA` (`R_X86_64_{64,PC32,PLT32}`), `Elf::object_extended` + `k1`-replayable `object_extended_reads`, per-section `Elf::Linked` `RX`/`R`/`RW` + `Patched` + `can_be_linked_extended`, and live `cc` `-no-pie`/`-pie`/`-static` linking test in `objects.rs`. **Next:** wire Heather's compiler codegen to emit constant tables into `.rodata` + `.rela.text` (for `.o`) and a `PF_R` segment (for executables), and support external C/multi-`.o` calls.
6. **Done (foundation) — Split general ELF64 parsing from semantic filters & import permissive test suites (§3B & §7):** built `k1`-replayable `lib/native/elf/parse.hthr` (`Elf::Raw::parse_elf`) + native-compilable `validate_elf64_u64` + formal soundness/completeness proof `lib/native/elf/sound.hthr` (`validate_elf64_u64_iff`), vendored 48 permissively licensed external + malformed ELF64 fixtures (`goblin`, `rust-elf`, Go `debug/elf`, edge cases) under `vendor/elf-tests/`, and built `crates/k1-cli/tests/elf_corpus.rs` running the proved native x86-64 validator over 61 real/edge binaries in milliseconds. **Next:** deepen `Elf::Raw` (symbol/relocation/dynamic table decoders, `SHN_XINDEX`), add `Linkable`/`Startable` refinement bridges, and expand `vendor/elf-tests/` with LLVM `yaml2obj` / `LinkSem` / `mold` fixtures.
7. **Unify `heather run` onto `Standalone` (§4 & §6):** once recursion works in `Standalone`, synthesize a proved `fn main` for `heather run f args…`, moving CLI I/O out of Rust and retiring the `lib/native/executable/` harness.
8. **Parameterize by ISA & add debug/packaging (§3A):** generalize `e_machine`, endianness, and page size for [ARM](arm-design.md); add `.eh_frame`, DWARF `.debug_line`, `.a` archives, Rust `extern "C"` bindings, and `PT_NOTE` System Contract / proof receipts.

### Resolved decisions

1. **Page-aligned `PF_R` header segment (`Q1` — Decided & Implemented):** Page-separated `PF_R` headers at `0x400000` (`p_offset = 0`) + `PF_R | PF_X` code at `0x401000` (`p_offset = 0x1000`) is the default emitter layout for all compiled Heather executables (`Elf::separated_file` / `separated_program_file`), trading ~3.9 KiB fixed size on tiny binaries for exact VMA model fidelity, W^X hygiene, loader portability, and zero-extra-page readiness for `.rodata` and static PIE.
2. **`SIGPIPE` default in `Standalone` programs (`Q2` / `system-contract-design.md` `Q5` — Decided):** Keep the kernel default (`SIG_DFL`) for plain CLI `Standalone` programs (matching POSIX/C filters without stderr spam, extra `_start` syscalls, or `execve`-inheritance hazards), name `errno 32` (`broken pipe`) in [`lib/std/world/error.hthr`](../../lib/std/world/error.hthr) and [`tell.hthr`](../../lib/std/world/tell.hthr), support opt-in / capability-driven `rt_sigaction(SIGPIPE, SIG_IGN)` when a program needs in-band broken-pipe handling (following the same conditional-prologue pattern as `main_reserve.hthr`), and state the choice explicitly in the binary's System Contract.
