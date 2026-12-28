# ELF object files and executables

Status: **overview of what is built, plus design for what comes next (2026-12-28).** Everything in [What we have today](#1-what-we-have-today) is checked in `lib/native` and `lib/x86` and used by `heather build` and `heather run`. Everything after that is a roadmap for correctness, missing features, unifying the two executable paths, loader portability, closing the remaining Rust trust gaps, hillclimbing against external ELF test suites, and replaying these proofs independently.

## In short

- **What works today.** Heather formalizes ELF64 for x86-64 in two specification-as-reader modules: [`Elf::read`](../../lib/native/object/format.hthr) for relocatable object files (`ET_REL`, linked by `cc`/`ld`/`lld`/`mold`) and [`Elf::read_program`](../../lib/native/executable/format.hthr) for static Linux executables (`ET_EXEC`, no linker). Writers are untrusted and proved to round-trip (`object_reads`, `written_reads`, `program_reads`). Linker and OS loader behavior are explicit hypothesis records (`Elf::Linked`, `Elf::Started`, `Linux::Begins`) with non-vacuity proofs (`can_be_linked`, `can_be_started`, [`Started`](../../lib/x86/Thread/Programs/Started.hthr)). The legacy pre-K1 fixed-template byte array style (`docs/native/compiler-theorem.md@legacy-final-2026-12`, `StaticElf64Image`, and `wave4/{elf64,k0_5_elf}.hthr`) is gone.
- **Correctness gaps in the current specs.** `Elf::read` does not yet reject section payloads overlapping the section header table (`e_shoff`), ignores `sh_addralign` (and `Elf::Linked` does not preserve section alignment), does not enforce `.strtab[0] == 0` or zeroed `sh_link`/`sh_info`/`sh_entsize` on non-symtab sections, and allows symbols in non-allocatable sections. `Elf::read_program` does not check that `e_entry` lies inside a `May::run` segment and ignores six of the eight fields of `PT_GNU_STACK`. `Elf::Linked` lacks `Rights::Sound`, inter-section disjointness, and per-section `R`/`RX`/`RW` permissions.
- **Two missing axes of features.** *For compilation:* `.rodata`/`.data`/`.bss` separation, `SHT_RELA` relocations and `SHN_UNDEF` imports, ISA parameterization (`e_machine`, endianness, page size) for [ARM](arm-design.md) and future targets, static PIE (`ET_DYN`), `.eh_frame`/DWARF debug sections, `.a` archives, Rust bindings, and `PT_NOTE` metadata. *For comparing to and analyzing foreign code:* separating a wider general ELF64 **parser** from stricter **semantic predicates** (`Linkable`/`Startable`), so Heather can parse GCC/Clang/rustc objects and binaries without weakening soundness.
- **Unify the two executable paths.** `heather run f args…` (`lib/native/executable/` specialized harness) and `heather build`/`run main.hthr` (`Standalone`, proving the full syscall trace through `exit_group`) should converge onto `Standalone` via a synthesized `fn main` once `Standalone` supports recursion. That removes the duplicated harness proofs, retires `Elf::Started`, lifts the 6-arg / 9-result / no-heap caps, moves Rust CLI I/O into proved Heather, and makes `heather run` binaries cacheable across arguments.
- **Minimize loader assumptions.** Today's executables assume `stack.low >= 2^46`, fixed `ET_EXEC` virtual addresses (`0x400000`, `0x1_0000_0000`), pre-mapped `stack.below`, `argc >= 1`, non-page-aligned first `PT_LOAD` rounding down over the ELF header, and strict `PT_GNU_STACK` enforcement. Each can be weakened or discharged by small proved `_start` prologues (following the pattern already proved by `main_reserve.hthr` for closed fds 0/1/2), stack probing / `--stack segment`, static PIE, and a printed + `PT_NOTE` System Contract.
- **Close the Rust trust gaps.** Both C `.h` header generation ([`c_header.rs`](../../crates/k1-cli/src/build/native/c_header.rs) + [`compile.rs`](../../crates/k1-cli/src/build/native/compile.rs)) and `heather run` CLI I/O ([`run.rs`](../../crates/k1-cli/src/run.rs) + [`start.rs`](../../crates/k1-cli/src/run/start.rs)) are unproved Rust today (with a real type-alias bug already found in `compile.rs`). The roadmap moves `heather run` I/O into synthesized `Standalone` `main`, moves `.h` emission into Heather, and later proves the generated header against a formal model of the ABI-relevant fragment of C (and Rust `extern "C"`).
- **Hillclimb against permissive external ELF suites.** Vendor permissively licensed fixtures (LLVM `llvm-readobj`/`lld`/`yaml2obj`, REMS `LinkSem`, `gimli-rs/object`, `goblin`, `mold`, Go `debug/elf`, `elftoolchain`, Corkami `pocs`) under `vendor/elf-tests/`. Running them fast requires compiling `Elf::read`/`Elf::read_program` natively (buffer/word-based rather than unary `ℕ`), making this a high-value dogfooding target.
- **Independent checking (`k1` and a second fast checker).** `crates/k1` stalls on ELF proofs today because of billion-scale `Nat` magic/tag comparisons (`0x464c457f`, `0x6474e551`), unshared substitution, unpacked `BitVec`, and fixed recursion/pending caps. Matching `e_ident` as bytes (as the ELF gABI defines it) and separating structural theorems from concrete byte-evaluation tests brings format proofs closer to `k1` replay without distorting the format design or violating [trust-base Rule 5](../trust-base.md#shortcuts-in-the-fast-kernel), while a compiled verified Heather kernel ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)) closes the single-fast-kernel gap for full machine-code and ELF certificates.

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
| **End-to-end theorem** | [`Elf::Exported`](../../lib/native/object/exported.hthr) | [`Elf::Runs`](../../lib/native/executable/runs.hthr), [`Standalone::Made`](../../lib/native/whole.hthr), [`MadeSo`](../../lib/native/promised.hthr) | Checked by the kernel before bytes are written |

Because `Elf::read` and `Elf::read_program` know nothing of the writers, the writer and reader cannot silently agree on a private broken layout. Anything not yet formally modeled (relocations, dynamic linking, unsupported section or segment types) is rejected with `None`.

### Module map

| Area | Files | Responsibility |
| --- | --- | --- |
| **Relocatable `.o` format & writer** | `lib/native/object/{format,write}.hthr` | Shared little-endian `Row` codec (`read_number`, `read_row`, `read_rows`, `row_bytes`, `row_read`, `header_widths`), `Elf::read`, `Elf::object`, `object_reads` |
| **Relocatable `.o` semantics & guards** | `lib/native/object/{linked,placed,exported,guarded,program,outcome}.hthr` | `Elf::Loaded`, `Elf::Linked`, `can_be_linked`, multi-routine layout (`placed`), `Elf::Exported`, precondition/aliasing guard stubs (`ud2` on failure), CLI proof hooks (`outcome`), plus negative/mutation controls in [`examples/object.hthr`](../../lib/native/examples/object.hthr) (`crossed_is_wrong`) |
| **Executable format** | `lib/native/executable/format.hthr` | `Elf::May`, `Elf::Segment`, `Elf::Stored` (BSS zero-fill via `with_zeros`), `Elf::Program`, `Elf::read_program`, `Elf::written_file`, `written_reads`, `program_reads` |
| **Single-function `heather run` harness** | `lib/native/executable/{started,starts,arguments,start,program,called,answer,begins,runs,outcome}.hthr` | `Elf::Started`, `can_be_started`, 2-segment wrapper binary (RW arg/result page + RX stub calling the routine then `write(1, …)`), `Elf::Runs` stopping at `write` |
| **Whole-program `fn main` (`Standalone`)** | `lib/native/{whole,promised}.hthr`, `lib/native/machine/main.hthr`, `lib/native/machine/main/{elf,fds,frame,linux,room}.hthr` | `Standalone::Made` / `MadeSo`, 1 RX segment + 0..2 BSS `Stored` segments, `_start` prologue (`main_reserve.hthr` for fd 0/1/2 + `argv` setup + call + `exit_group`), `Growing` heap OOM semantics |
| **ELF → x86/Linux bridge** | `lib/x86/Thread/{Image,Start,Programs/Files}.hthr` | `Image::of` (`Elf::Program → Image`), `Elf::Is`, `Linux::Begins`, `Process`, `Elf::Started::of` proving `Elf::Started` from `Linux::Begins` |

### What `Elf::read` accepts today (`ET_REL`)

[`lib/native/object/format.hthr`](../../lib/native/object/format.hthr) accepts only ELF64, little-endian, version 1, System V (`EI_OSABI = 0`, `EI_ABIVERSION = 0`, 7 zero pad bytes), `ET_REL` (`1`), `EM_X86_64` (`62`), `e_entry = 0`, `e_phoff = 0`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 0`, `e_phnum = 0`, `e_shentsize = 64`:

- Section 0 must be all zeros (`SHT_NULL`). Remaining sections must have `sh_addr = 0`, strictly ascending non-overlapping file ranges starting at offset `>= 64`, `sh_type ∈ {SHT_PROGBITS(1), SHT_SYMTAB(2), SHT_STRTAB(3)}`, and `sh_flags ∈ {0, SHF_ALLOC|SHF_EXECINSTR(6)}`.
- Exactly one `SHT_SYMTAB` section (`sh_entsize = 24`, byte length divisible by 24), with all-zero symbol 0 and `sh_link` pointing to a `SHT_STRTAB` section.
- `sh_info >= 1` splits local symbols (`Object::inside`, `st_info ∈ {1, 2}`) from global symbols (`Object::symbols`, `st_info ∈ {17, 18}`). Every symbol must have default visibility (`st_other = 0`), a valid section index (`1..shnum-1`, rejecting `SHN_UNDEF` and special indices), and `st_value + st_size <= section.len()`.
- Global symbol names must be pairwise distinct (`all_differ`). Local symbols (`Object::inside`) are exposed for debuggers and profilers (`tables`, `helper::mix`, `calls::f::preconditions`) and are intentionally unconstrained by `Elf::Linked`.

`Elf::object` emits four sections in fixed order: `.symtab`, `.text` (64-byte aligned, holding constant tables first, then built-ins, entrances, routines, and guard stubs), `.strtab`, and an empty `.note.GNU-stack` (`SHT_PROGBITS`, flags `0`).

### What `Elf::read_program` accepts today (`ET_EXEC`)

[`lib/native/executable/format.hthr`](../../lib/native/executable/format.hthr) accepts only ELF64, little-endian, version 1, System V, `ET_EXEC` (`2`), `EM_X86_64` (`62`), `e_phoff = 64`, `e_shoff = 0`, `e_flags = 0`, `e_ehsize = 64`, `e_phentsize = 56`, `e_phnum <= 1000`, `e_shentsize = 0`, `e_shnum = 0`, `e_shstrndx = 0`:

- Program header 0 must be `PT_GNU_STACK` (`0x6474e551`) with `p_flags = PF_R|PF_W` (`6`).
- Every remaining program header must be `PT_LOAD` (`1`) with `p_filesz <= p_memsz`, `p_align = 4096`, `p_flags ∈ {PF_R(4), PF_R|PF_X(5), PF_R|PF_W(6)}` (no `RWX`), and `well_placed`:
  - `p_offset % 4096 == p_vaddr % 4096`,
  - strictly ascending, page-disjoint virtual ranges (`next_page(end) <= p_vaddr / 4096`),
  - `65536 <= p_vaddr`, and `p_vaddr + p_memsz + 4096 <= 2^47`.
- Segments with `p_filesz < p_memsz` represent zero-filled tails (BSS) via `Stored` and `with_zeros`.

Two writers target `Elf::read_program`:

1. **`heather run f args…` (`Elf::call_file`):** 2 `PT_LOAD` segments — `RW` data at `0x40_0000 + 232` (72-byte capture area for up to 9 return words + serialized arguments) and `RX` code at `0x1_0000_0000 + 232 + data.len()` (sets up registers, calls `f`, stores results, invokes `write(1, …)` then `exit_group(0)`). The theorem `Elf::Runs` stops *at* the `write` syscall.
2. **`heather build`/`run main.hthr` (`Standalone`):** 1 `RX` segment starting at `0x4000B0`, `0x4000E8`, or `0x400120` (depending on whether 0, 1, or 2 BSS segments follow) plus 0..2 `RW` BSS `Stored` segments for I/O buffers (`room_part` in [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr)). The theorem `Standalone::Made` (or `MadeSo` for `RoomVec`/`Growing` programs) proves the full syscall trace against `Process` + `Linux::Begins` through `exit_group`.

### Current test coverage

- [`crates/k1-cli/tests/objects.rs`](../../crates/k1-cli/tests/objects.rs) and [`separate_compilation.rs`](../../crates/k1-cli/tests/separate_compilation.rs): compile object files, link against C callers with `cc` (and up to four linkers where installed: `ld.bfd`, `ld.gold`, `lld`, `mold`), compare results against C reference implementations, test guard-failure `SIGILL`, empty/`NULL` buffers, and page-boundary buffers.
- [`crates/k1-cli/tests/executables.rs`](../../crates/k1-cli/tests/executables.rs) and [`executables_with_files.rs`](../../crates/k1-cli/tests/executables_with_files.rs): build and execute standalone Linux binaries (`cat`, `wc`, `grep`, `last_first`, `primes`, full-disk error status, slow pipes, 3,000 arguments, 100 KB arguments, closed fds 0/1/2).
- [`lib/native/examples/object.hthr`](../../lib/native/examples/object.hthr): unit proofs that damaged object files are rejected by `Elf::read`, and `crossed_is_wrong` proving that swapping two symbols' offsets genuinely refutes `Elf::Exported`.

---

## 2. Correctness improvements to the current formalization

Before widening ELF support, several concrete soundness, precision, and hygiene gaps in the existing specs should be closed:

| # | Location | Current behavior | Risk / gap | Fix |
| --- | --- | --- | --- | --- |
| 1 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read`) | `read_parts` starts at offset `64` and checks section-to-section ordering, but never checks `header.sections` (`e_shoff`) against `[0, 64)` or section payloads | A crafted `.o` whose section header table overlaps the ELF header or `.text` bytes is accepted by `Elf::read` | Require `e_shoff >= 64` (and `e_shoff % 8 == 0`), `e_shoff + e_shnum * 64 <= file.len()`, and disjointness between `[e_shoff, e_shoff + e_shnum * 64)` and every section's `[sh_offset, sh_offset + sh_size)` |
| 2 | [`object/format.hthr`](../../lib/native/object/format.hthr) & [`linked.hthr`](../../lib/native/object/linked.hthr) | `Part.align` (`sh_addralign`) is parsed and discarded: never validated in `read` and absent from `Section` and `Elf::Linked` | Invalid non-power-of-2 alignments pass `read`; worse, once aligned SIMD (`movaps`/`vmovdqa`) or aligned data tables are emitted, `Linked` cannot guarantee `place(k) % align == 0` | Validate `align == 0 \|\| is_pow2(align)` in `read_part`, store `align` on `Section`, and require `s.align <= 1 \|\| place(k).to_nat() % s.align == 0` in `Elf::Linked` |
| 3 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`names_in`, `read_symbol`) | `names_in` does not check `names.get(0) = Some(0)`; `read_symbol` does not check that global symbols have non-empty names or reside in a loaded section | ELF gABI requires byte 0 of every `SHT_STRTAB` to be `\0`; a global symbol pointing to a `Use::none` section gets an `address` in `Linked.symbols` even though `Linked.loaded` never loads that section | Require `names[0] == 0` in `names_in`; reject empty names for global symbols; require global symbols to reference a loaded section (or restrict `Linked.symbols` to loaded sections) |
| 4 | [`object/format.hthr`](../../lib/native/object/format.hthr) (`read_part`) | `sh_link`, `sh_info`, and `sh_entsize` are unchecked for `SHT_PROGBITS` and `SHT_STRTAB` | Non-symtab sections can carry arbitrary garbage in link/info/entsize fields | Require `sh_link = 0`, `sh_info = 0`, `sh_entsize = 0` on `SHT_PROGBITS` and `SHT_STRTAB` (relaxing explicitly when `SHF_MERGE` or `SHT_RELA` is added) |
| 5 | [`object/linked.hthr`](../../lib/native/object/linked.hthr) (`Loaded`, `Linked`) | `Linked` does not include `Rights::Sound(own)`, does not require distinct sections to be disjoint in memory, and has no per-section read/write/no-exec distinction | Acceptable while only a single `.text` section exists; immediately breaks once `.rodata`, `.data`, or `.bss` are added (two sections could alias in `Linked`, or constant tables could be writable) | Add `sound: Rights::Sound(own)`, pairwise section disjointness, and per-section `Mapped`-style rights (`R`, `RX`, `RW`) to `Elf::Linked`, updating `can_be_linked` |
| 6 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`read_program`) | `program_header` returns `entry` without checking that `entry` falls inside any `May::run` segment | `Elf::read_program` accepts an ELF with `e_entry = 0`, `e_entry` in unmapped memory, or `e_entry` in a `May::write` data segment | Check `∃ s ∈ segments, s.may = May::run ∧ s.address <= entry ∧ entry < s.address + s.content.len()` inside `read_program` (or as a proved structural check on `Program`) |
| 7 | [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`after_stack`) | Checks only `p_type = 0x6474e551` and `p_flags = 6`; ignores the other six fields (`p_offset`, `p_vaddr`, `p_paddr`, `p_filesz`, `p_memsz`, `p_align`) | A `PT_GNU_STACK` with nonzero `p_filesz` (malformed) or nonzero `p_memsz` (changes initial stack size on some loaders) is silently accepted | Require `p_offset = 0`, `p_vaddr = 0`, `p_paddr = 0`, `p_filesz = 0`, `p_memsz = 0` (and `p_align ∈ {0, 8, 16}` when widening for foreign binaries) |
| 8 | [`object/format.hthr`](../../lib/native/object/format.hthr), [`executable/format.hthr`](../../lib/native/executable/format.hthr) | Raw numeric literals inline (`0x464c457f`, `0x6474e551`, `62`, `17`, `18`, `4`, `5`, `6`) | Hard to audit against the ELF gABI; also hurts `k1` replay (see [§8](#8-improving-k1-and-independent-replay)) | Extract named constants (`ELF_MAGIC`, `ET_REL`, `ET_EXEC`, `ET_DYN`, `EM_X86_64`, `PT_LOAD`, `PT_GNU_STACK`, `PF_R`, `PF_W`, `PF_X`, `SHF_ALLOC`, `SHF_WRITE`, `SHF_EXECINSTR`, `STB_GLOBAL`, `STT_FUNC`) in a shared `elf/constants.hthr` |
| 9 | [`lib/native/executable/`](../../lib/native/executable/format.hthr) | No negative/mutation test suite comparable to [`examples/object.hthr`](../../lib/native/examples/object.hthr) | Spec regressions (e.g. accepting overlapping pages, `RWX` segments, truncated files, or wrong `e_entry`) are only caught indirectly | Add `lib/native/examples/executable.hthr` with refusal theorems for malformed executables and a mutation proof (wrong `e_entry` or swapped segment bytes refutes `Standalone::Made`) |

None of items 1–9 requires changing the compiler's intermediate language or machine code; all are local improvements to `lib/native/object/`, `lib/native/executable/`, and `lib/x86/Thread/Programs/Files.hthr`.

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
| **`stack.low >= 2^46`** | `Linux::Begins.high` ([`Start.hthr`](../../lib/x86/Thread/Start.hthr)) | `qemu-x86_64`, gVisor, WSL1, FreeBSD Linuxulator, low-`mmap_base` / 39-bit VA kernels, sandboxes | **Remove for non-heap programs** (they never call `mmap`). For heap programs, either use hint-free `mmap(NULL, …)` or strengthen `Linux.hthr` so `MAP_FIXED_NOREPLACE` is modeled as returning `-EEXIST` whenever the hint collides with any existing mapping (including the stack), falling back to `mmap(NULL, …)` instead of assuming the stack lives above `2^46` |
| **Fixed `ET_EXEC` addresses** (`0x400000`, `0x1_0000_0000`, `0x1000_0000`) | [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr), [`executable/program.hthr`](../../lib/native/executable/program.hthr) | Loaders requiring PIE/ASLR, high `vm.mmap_min_addr`, custom containers/unikernels | Emit **static PIE (`ET_DYN`)**. Heather's code is already RIP-relative; `Linux::Begins` then quantifies over any page-aligned load bias `base` chosen by the loader, with all `PT_LOAD` segments shifted by `base` |
| **Non-page-aligned first `PT_LOAD`** (`p_offset = 0xB0`/`0xE8`/`0x120`, `p_vaddr = 0x4000B0`/…) | [`machine/main/elf.hthr`](../../lib/native/machine/main/elf.hthr) | Minimal ELF loaders that reject non-page-aligned `p_vaddr`; also causes Linux to round down to `0x400000`, silently mapping the ELF header & phdrs as **`RX`** | Place ELF header + phdrs in a page-aligned `PF_R` segment (`p_offset = 0, p_vaddr = 0x400000`, or `0x0` in static PIE) and start the `PF_R \| PF_X` code segment on the next page (`0x401000`), costing at most 4 KiB of file/VA padding while eliminating executable headers and matching every standard loader |
| **Pre-mapped `stack.below`** (`program.room` bytes live below `RSP`) | `Linux::Begins.stack` ([`Start.hthr`](../../lib/x86/Thread/Start.hthr)) | Linux lazy stack growth (a single `sub rsp, N` with `N > 4096` can skip the guard page and `SIGSEGV`), tightened `ulimit -s`, non-growing stacks in emulators/sandboxes | Port the two proved stack providers from [`system-contract-design.md`](system-contract-design.md): (1) **page-touch probing** (`StackTouch`: touch one byte per 4 KiB page for frames > 4 KiB), and (2) optional **`--stack segment`** (put the entire fixed stack in a BSS `PT_LOAD` segment and switch `RSP` at `_start`, removing kernel stack-growth assumptions completely) |
| **`argc >= 1`** (`count: 1 + command.args.length()`) | `Linux::Begins.count` ([`Start.hthr`](../../lib/x86/Thread/Start.hthr)), [`last_text.hthr`](../../lib/native/machine/last_text.hthr), [`arguments.hthr`](../../lib/native/arguments.hthr) | Linux < 5.18, older QEMU user-mode, FreeBSD Linuxulator, or custom `execve(path, {NULL}, envp)` callers — today `LastText::code` dereferences NULL (`SIGSEGV`) and `Arguments::count` underflows `0 - 1` to `u64::MAX` on `argc == 0` | Branch over the `.loop` in `LastText::code` when `r9 == 0`, guard `Arguments::count`/`name` on `argc == 0`, and shrink `Linux::Begins` to `argc >= 0` |
| **Non-executable stack (`PT_GNU_STACK`)** | `Image::rights`, `after_stack` ([`executable/format.hthr`](../../lib/native/executable/format.hthr)) | Minimal kernels / non-Linux ELF loaders that ignore `PT_GNU_STACK` and leave the stack `RWX` | **Already minimal:** `Image::rights` setting `code = None` on the stack only restricts what our own thread may jump to (it does not assume hardware NX enforcement), while emitting `PT_GNU_STACK` (`PF_R \| PF_W`, zero sizes) gives defense-in-depth |
| **Default `SIGPIPE` termination** | [`outside-world-design.md` §14](../language/outside-world-design.md#14-what-machine-code-has-to-give) | Any pipe consumer closing early (`prog \| head -n 1`) kills the process unless `SIGPIPE` is ignored | Either ignore `SIGPIPE` at `_start` via `rt_sigaction` (so broken pipes surface cleanly as `-EPIPE` `Result::Err`) or declare `SIGPIPE` handling explicitly in the binary's System Contract |
| **`p_align = 4096` hardcoded** | `executable/format.hthr` | 16 KiB / 64 KiB page systems (ARM64 Linux, Apple Silicon Linux VMs) | Parameterize segment alignment by target max page size (`4096` on x86-64, `65536` on AArch64) |
| **Linker diversity for `.o` files** | [`object/format.hthr`](../../lib/native/object/format.hthr), [`object/write.hthr`](../../lib/native/object/write.hthr) | Strict linkers (`ld.bfd`, `ld.gold`, `lld`, `mold`, musl/glibc static PIE) rejecting missing `.strtab[0] = 0`, invalid `sh_addralign`, or unexpected `.note.GNU-stack` flags | Fix items 1–4 in [§2](#2-correctness-improvements-to-the-current-formalization), emit standard `SHT_PROGBITS` `.note.GNU-stack` with flags `0` (already done), and run CI link tests across all installed linkers |
| **`Undisturbed` / `Heeds`** | `lib/x86/Thread` | External `ptrace`, `/proc/pid/mem`, asynchronous signal handlers, kernel bugs | Irreducible OS trust boundary — keep it explicit and small, and publish a machine-readable **System Contract** (printed on `heather build --contract` and optionally embedded in a `PT_NOTE` section, as designed in [`system-contract-design.md`](system-contract-design.md)) summarizing the exact CPU features, syscalls, stack bound, and loader hypotheses each binary relies on |

**Rule of thumb:** If an assumption can be discharged by <100 bytes of proved `_start` code (like `main_reserve.hthr` for closed fds 0/1/2, `argc == 0` handling, or stack-probe touches), discharge it in code. If it is genuinely irreducible (CPU semantics, `SYSCALL` contract, `PT_LOAD` mapping), state it once in `Linux::Begins` and surface it in the binary's System Contract.

---

## 6. Closing the remaining Rust trust gaps (`.h` header and `heather run` I/O)

As [`docs/trust-base.md`](../trust-base.md#compiled-programs) notes honestly, even when the ELF bytes themselves are kernel-checked, two Rust components sit right at the boundary of user trust today:

### 1. Unproved C header generation (`c_header.rs` + `compile.rs`)

[`crates/k1-cli/src/build/native/c_header.rs`](../../crates/k1-cli/src/build/native/c_header.rs) and `shape()` in [`crates/k1-cli/src/build/native/compile.rs`](../../crates/k1-cli/src/build/native/compile.rs) (unproved Rust) generate the `.h` file that C callers `#include`. Today it:

- scrapes the elaborated term produced by `by read` to recover parameter types, return constructors, and enum names;
- hand-computes System V AMD64 struct field layouts and trailing padding (`uint8_t unused[8 - bytes]`);
- emits `const` qualifiers for read-only buffers, stack-size comments, and lists of tested vs. assumed preconditions.

This is not a hypothetical risk: the December 2026 audit ([`audit-2026-12-25.md`](../infrastructure/audit-2026-12-25.md)) already found a real bug in `compile.rs:422` (`trial.import(id + i)` assumes constructor `DeclId`s immediately follow the return type's `DeclId`, which corrupts generated enum names when a function returns a multi-constructor type through a type alias). A silent mismatch in struct padding, signedness, parameter order, or `const` mutability between the `.h` header and `Elf::Exported` causes UB at the C call boundary while every Heather theorem stays green.

### 2. Unproved `heather run` CLI I/O (`run.rs` + `run/start.rs`)

For single-function execution (`heather run f args…`), [`crates/k1-cli/src/run.rs`](../../crates/k1-cli/src/run.rs) and [`crates/k1-cli/src/run/start.rs`](../../crates/k1-cli/src/run/start.rs) perform unproved Rust work on both sides of the binary:

- parsing CLI text into `Native::Word` / byte buffers;
- hardcoding segment addresses (`DATA = 0x40_0000`, `CODE = 0x1_0000_0000`, `HEADERS = 232`) to assemble/inspect the wrapper;
- reading raw bytes from the child's stdout after `Elf::Runs` ends at `write(1, …)`, chasing returned pointers into the dumped data segment, interpreting `SIGILL` as precondition failure, and pretty-printing the result.

*(Separately, [`crates/k1-cli/src/processor/measure.rs`](../../crates/k1-cli/src/processor/measure.rs) writes a raw unverified ELF for hardware microbenchmarking in `heather processor`; that affects only optimization heuristics, never compiled user code or proofs.)*

### Staged TODO: moving both into proved Heather

1. **Move `heather run` I/O into Heather via `Standalone` unification ([§4](#4-unifying-main-standalone-and-single-function-heather-run-executables)).**
   - Once `heather run f args…` synthesizes a `Standalone` `fn main`, CLI argument parsing, precondition reporting, result formatting, and stdout/stderr writes are ordinary Heather code proved through `exit_group`. Rust is reduced to `execve` (or spawning the checked binary and forwarding its stdio/exit status).
2. **Move `.h` (and future Rust `.rs`) header emission into Heather.**
   - Have Heather itself construct the `.h` text directly from the same typed `Export` / `Convention` / `Guard` metadata that `Elf::object` and `Elf::Exported` already consume — eliminating `compile.rs`'s fragile term scraping and fixing the `id + i` type-alias bug structurally.
   - Prove structural agreement immediately: every function declared in the header has an exported global symbol in `Elf::read(file)` with the same name, every parameter/return register count matches `Convention`, every mutability (`const` vs non-`const`) matches `changing(wrote)`, every stack bound matches `Exported`, and every assumed precondition matches `tested`/`assumed`.
3. **Prove the `.h` header against a formal model of C (and Rust `extern "C"`).**
   - Once Heather has a formal model of the **ABI-relevant subset of C** — C declaration syntax (`stdint.h` types, pointers, `const`, `enum`, `struct`), System V AMD64 aggregate layout/alignment/padding rules, and C-to-register/stack parameter & return classification (a compact ABI model rather than all of ISO C UB/expression semantics) — prove the end-to-end header soundness theorem:
     > Parsing the emitted `.h` text under the C/SysV ABI model yields declarations whose C call lowering satisfies the exact `Native::plain_convention` preconditions required by `Elf::Exported`, and whose C return reconstruction recovers the Heather return value.
   - Apply the same pattern to Rust `extern "C"` + `#[repr(C)]` bindings once modeled, and keep C/Rust integration tests (`objects.rs`) as empirical cross-checks against real `cc`/`rustc` compilers.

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

Today, `crates/k1-cli/tests/library.rs` replays `lib/std` and `lib/k1` through the small reference kernel (`crates/k1`), but skips `lib/native`, `lib/x86`, and `lib/std/cost/native` completely ([`docs/trust-base.md`](../trust-base.md#the-two-kernels)). Every ELF, compiler, and machine-code proof currently rests on `k1-arena` alone.

### Why `crates/k1` stalls on ELF and `native` proofs today

Reading [`crates/k1/src/reduce.rs`](../../crates/k1/src/reduce.rs), [`expr.rs`](../../crates/k1/src/expr.rs), and [`nesting.rs`](../../crates/k1/src/nesting.rs) pinpoints the exact bottlenecks:

1. **Billion-scale unary `Nat` comparisons forced by `Refl()`.** `k1` reduces `ElimNat` by counting down one `pred()` at a time. In [`object/write.hthr`](../../lib/native/object/write.hthr) (`header_read`) and [`executable/format.hthr`](../../lib/native/executable/format.hthr) (`header_starts`, `stack_first`), `Refl()` drives `same(0x464c457f, 0x464c457f)` (`1.18 × 10⁹` steps) and `same(0x6474e551, 0x6474e551)` (`1.69 × 10⁹` steps). Downstream, `object/linked.hthr` calls `le_of_leb(pow(2, 47), pow(2, 64), Refl())`.
2. **Call-by-name without sharing and universe-copying.** `sub` duplicates substituted terms across every occurrence, and `Fuel::levels` copies universe-closed subterms whenever `args` is non-empty (`issues/small-kernel-copies-bodies-with-a-universe.md`). In `write.hthr`'s `read_whole`, `Refl()` forces `BitVec::to_nat` / `digit` on 38 ASCII bytes, blowing up exponentially under call-by-name.
3. **Unpacked `BitVec` and `MAX_PENDING` eliminator frames.** Every `u8`/`u64` is a spine of `BCons` constructors. Inside `whnf_inner`, `MAX_PENDING` (`reduce.rs`) caps the heap `Vec` of suspended eliminator frames (`Rec`, `Proj`, `ElimNat`, etc.): `BitVec::digit(n).snd` pushes two frames per unit of `n`, so any `BitVec::of_nat(_, n)` with `n >= 2048` hits `Error::Depth` at `MAX_PENDING = 4096`. *(Note: the Rust call-stack limit defaults to `USUAL = 160` only for unwrapped library callers; `heather` CLI and `library.rs` already run at `DEEP = 4000` on a 128 MiB stack via `nesting::deep`.)*

### Two-track plan (honoring trust-base Rule 5 and Question 101)

[Rule 5 of `docs/trust-base.md`](../trust-base.md#shortcuts-in-the-fast-kernel) and [Question 101](../questions.md) are deliberate and worth preserving: **the small reference kernel (`crates/k1`) must stay tiny and free of arithmetic, bitvector, call-by-need, and call-arg-before-unfold shortcuts.** Keeping `k1` substitution-based preserves architectural diversity against `k1-arena`, while the Lean-proved checker (`lean/k1`) already verifies the majority of `native` and `x86` declarations with proved-sound shortcuts.

#### Track 1: Proof-side wins without distorting ELF definitions (zero kernel TCB growth)

Crucially, the stalls in `object/{format,write}.hthr`, `object/linked.hthr`, and `executable/format.hthr` are **proof-term issues, not format-design flaws**:

1. **Generalize large wire constants in round-trip proofs instead of forcing unary `Refl()`.**
   - Even if `e_ident[0..4]` is read as four bytes (matching `unsigned char e_ident[EI_NIDENT]` in the gABI), integer tags like `PT_GNU_STACK = 0x6474e551` should remain normal integer fields. Proving `header_read`, `header_starts`, and `stack_first` through a helper parameterized by an abstract `tag: ℕ` with `h: same(tag, CONST) = true` (discharged by `same_self(CONST)`) keeps `whnf` stuck on the variable and lets `k1`'s `same()` discharge the midpoint in `O(1)` — zero distortion to the ELF spec!
   - Replace `le_of_leb(pow(2, 47), pow(2, 64), Refl())` in `object/linked.hthr` and `executable/starts.hthr` with `Nat::power_gap` (`std::num::facts`), and replace `write.hthr`'s 38-byte `read_sections` `Refl()` with a structural proof reusing `Bytes::read_write_cstr`.
2. **Split structural ELF theorems from concrete `Refl()` byte-evaluation tests.**
   - Structural proofs (`row_read`, `rows_read`, `object_reads`, `written_reads`, `program_reads`, `can_be_linked`, `can_be_started`) are parametric in the bytes and addresses and need no packed-word computation.
   - Concrete byte-level evaluation tests (`examples/object.hthr`, `examples/executable.hthr`, compiled-binary certificates) stay in separate leaf modules.
3. **Add ELF format modules to `k1` replay CI.**
   - Add `lib/native/object/{format,write,linked}.hthr` and `lib/native/executable/format.hthr` to [`crates/k1-cli/tests/library.rs`](../../crates/k1-cli/tests/library.rs) so `heather replay` (reference kernel) checks them automatically with zero unfinished proofs.

#### Track 2: Rule-5-clean hygiene in `crates/k1` and an independent second fast checker

1. **Tiny, strictly Rule-5-clean hygiene in `crates/k1`:**
   - **Raise `MAX_PENDING`** in [`reduce.rs`](../../crates/k1/src/reduce.rs) (already fuel-bounded per push) so non-tail-recursive `Nat` recursions like `BitVec::digit(4096)` do not abort prematurely with `Error::Depth`.
   - **Track `has_univ_params: bool` on `Data`** in [`expr.rs`](../../crates/k1/src/expr.rs) (exact syntactic analogue of `loose: u64`) so `Fuel::levels` skips universe-closed subterms without copying or breaking `Arc` sharing ([`small-kernel-copies-bodies-with-a-universe.md`](../../issues/small-kernel-copies-bodies-with-a-universe.md)).
   - Keep `check.rs` small and recursive (do not add call-by-need closures or rewrite `check.rs` into a continuation machine); gate any `k1` change on `scripts/kernel-mutants --kind chosen` and `scripts/kernel-damage`.
2. **Independent second fast checker for full ELF, `x86`, and `native` certificates.**
   - Concrete compiled-binary certificates (`Refl()` over encoded x86 bytes and `Elf::written_file`) genuinely need fast word/byte evaluation. Independent verification comes from a **second fast kernel with a different implementation and trust root**:
     - **Self-hosted verified Heather kernel (`lib/k1/kernel/`):** compiled natively via `lib/native` into a standalone static ELF64 checker ([`k1-self-hosting-plan.md`](../kernel/k1-self-hosting-plan.md)), giving a proved-correct fast checker independent of `k1-arena`'s Rust code.
     - **Lean-proved checker (`lean/k1`):** accelerating the already proved-sound Lean checker ([`k1-lean-checker-too-slow.md`](../../issues/k1-lean-checker-too-slow.md)) for independent replay of `native` and `x86`.
   - Note the virtuous circle: compiling `lib/k1/kernel` into a fast standalone ELF64 executable directly exercises `.rodata`, recursion/stack probing, static PIE, and low-assumption Linux startup from §§3–5.

---

## 9. Order of work and open questions

### Suggested sequence

1. **Extract reusable `lib/std` primitives & tighten existing ELF specs (§2):** factor general helpers (`Option::guard`, `Nat::is_pow2`, `Nat::apart`, checked `List::slice`, `List::distinct_bit`, reusable `std::data::bytes` little-endian `Row`/C-string codec); fix `e_shoff` overlap, `sh_addralign` + alignment in `Elf::Linked`, `.strtab[0] == 0`, strict `sh_link`/`sh_info`/`sh_entsize`, `e_entry` in a `May::run` segment, `PT_GNU_STACK` zero fields, named constants, and `examples/executable.hthr` negative/mutation proofs.
2. **Make ELF format modules `k1`-replayable (§8):** apply the zero-distortion generalized-literal `same_self` proof pattern, structural `read_sections`, and `Nat::power_gap`, land Rule-5-clean `k1` hygiene (`MAX_PENDING`, `has_univ_params`), and add `object/{format,write,linked}` + `executable/format` to `library.rs` replay.
3. **Separate `.rodata`/`.data`/`.bss` and add minimal `SHT_RELA` (§3A):** get constant tables out of `RX` `.text`, strengthen `Elf::Linked` with `Rights::Sound`, disjointness, and per-section rights, and unblock external C calls and multi-`.o` linking.
4. **Harden loader portability (§5):** fix `argc == 0`, drop `stack.low >= 2^46` (via `MAP_FIXED_NOREPLACE` collision disjointness or non-heap guarding), page-align the first `PT_LOAD` so headers are `PF_R` rather than `PF_R|PF_X`, port stack probing + `--stack segment`, and move executables to static PIE (`ET_DYN`).
5. **Unify `heather run` onto `Standalone` (§4 & §6 Step 1):** once recursion works in `Standalone`, synthesize a proved `fn main` for `heather run f args…`, moving CLI I/O out of Rust and retiring the `lib/native/executable/` harness.
6. **Move `.h` (and Rust) header generation into Heather (§6 Steps 2–3):** fix `compile.rs:422`'s `id + i` type-alias bug via `module.families`, move `.h` emission into `lib/native/object/header.hthr`, and then prove the generated header against a formal model of the ABI-relevant subset of C once available.
7. **Split general ELF64 parsing from semantic filters & import permissive test suites (§3B & §7):** widen the parser for foreign GCC/Clang/`rustc` binaries, vendor permissive fixtures (`llvm-readobj`/`yaml2obj`, `LinkSem`, `object`, `goblin`, `mold`, Corkami) under `vendor/elf-tests/`, and compile `Elf::read`/`Elf::read_program` natively to hillclimb coverage in milliseconds.
8. **Parameterize by ISA & add debug/packaging (§3A):** generalize `e_machine`, endianness, and page size for [ARM](arm-design.md); add `.eh_frame`, DWARF `.debug_line`, `.a` archives, and `PT_NOTE` System Contract / proof receipts.

### Open questions

1. **Page-aligned `PF_R` header segment vs. minimal binary size.** Splitting the ELF header into a `PF_R` page at `0x400000` and starting `PF_R | PF_X` code at `0x401000` removes executable headers and satisfies strict loaders, at the cost of ~4 KiB of file size on tiny programs like `hello`. *Recommended:* make page-separated `PF_R` / `PF_R|PF_X` the default (security and loader portability outweigh 4 KiB).
2. **`SIGPIPE` default in `Standalone` programs.** Should `_start` ignore `SIGPIPE` by default (like Rust and Go binaries, so broken pipes become `Result::Err`) or leave the kernel default (matching C/POSIX utilities like `yes` and `cat`)? *Recommended:* expose a per-program choice or default to `SIG_IGN` when `main` returns `Result` and document it in the binary's System Contract.
3. **C ABI model scope for proving `.h` headers.** Should we formalize a small standalone System V AMD64 C-declaration + aggregate-layout model directly in `lib/native/c_abi/`, or wait for a broader C semantics? *Recommended:* formalize the small declaration + SysV layout/classification subset directly — it is small, self-contained, and enough to prove `.h` header soundness without needing full ISO C expression semantics.
