# Native compilation status and capabilities

Last updated **2026-12-30** (`master` at `45166a9`).

This is the single status page for what Heather's verified native compiler ([`lib/native`](../../lib/native/entry.hthr)) can compile today, what exists only in the IR or library, what is missing, and what is needed so Heather can represent everything Rust or Lean can — and more — without lexical hacks and at native speed.

For architecture and proof design, see [the native compiler design](compiler-design.md), [ELF object files and executables](elf-design.md), and [what you trust when Heather says "proved"](../trust-base.md). For CLI usage, see [`crates/k1-cli/README.md`](../../crates/k1-cli/README.md).

---

## 1. Snapshot: what works end-to-end today

Heather has **one** native compiler, written and proved in Heather itself, targeting Linux x86-64 (`x86-64-v1`: `cmov` + `sse2`, plus `syscall` for standalone executables) against [Rattle's x86-64 model](rattle-x86-port.md). No C compiler participates in code generation.

You can currently build and verify:

- **Relocatable object files (`.o`), static archives (`.a`), and C/Rust FFI bindings** via `heather build --export`:
  - Functions on machine words (`u8`–`u64`, `i8`–`i64`), `Bool`, flat structs/enums, slices/buffers (`List<uN>`), and explicit/auto-vectorized `Lanes`, including recursive functions and arbitrary argument/return arities.
  - Dedicated `.rodata`, `.data`, `.bss`, `SHT_RELA` (`R_X86_64_PC32`, `R_X86_64_PLT32`), multi-`.o` compositional linking (`--extern`, zero axioms via [`Elf::compose_exported`](../../lib/native/object/compose.hthr)), `--archive`, `--contract`, `--note`, proved C99 `.h` headers, and proved Edition 2024 Rust bindings (`--rust`).
  - Automatic runtime guards (`SIGILL`) at the FFI boundary for decidable preconditions, proof fields inside structs, and mutable buffer aliasing.
- **Standalone static Linux executables** via `heather build` / `heather run` on `fn main`:
  - Static `ET_EXEC` and ASLR static PIE (`--pie`, `ET_DYN` + `DF_1_PIE`), dedicated `PF_R` `.rodata`, `--stack segment` (`room = 0` kernel stack assumption), page-by-page stack probing for frames > 4 KiB, closed-fd `0`/`1`/`2` reservation, page-0 `PT_NOTE` (`--note`), and System Contracts (`--contract`).
  - Lent I/O and OS capabilities (`args: List<Text>`, `&mut impl Read`/`Write`, `WholeLines`, `StandardDisk`, `LineDisk`, `Output`, `Errors`) and dynamically growing Linux `mmap` (`MAP_FIXED_NOREPLACE`) memory via `Growing` / `RoomVec` with non-vacuous OOM contracts (`Out_of_room`).
- **Proof-carrying e-graph optimization:** all 42 programs in [the race](../../bench/results/README.md) compile and run (median ~1.0× `gcc -O2`; see [`work/benchmarks.md`](../../work/benchmarks.md) for current caveats and measurement plans).

---

## 2. Capability matrix

Legend: **Done** = works end-to-end and proved in `heather build`; **IR / Partial** = proved in `lib/native` or `lib/std` but not yet wired cleanly through the surface/driver; **Not yet** = missing.

### A. Types and data representations

| Capability | Status | Today | What is missing |
| --- | --- | --- | --- |
| Machine integers (`u8`–`u64`, `i8`–`i64`) & `Bool` | **Done** | Full arithmetic, shifts, rotates, signed/unsigned division, bit counts, casts (`lib/native/op.hthr`) | Hardware `popcnt`/`tzcnt`/`lzcnt` target levels ([`native-processor-levels.md`](../../issues/native-processor-levels.md)) |
| Fixed-layout structs & enums (`Option`, `Result`, tagged unions) | **Done** | Multi-constructor returns, C99 & Rust `#[repr(C)]` ABI models, guard proofs for refined fields | Custom layouts / niche packing / tagged pointers ([representations](representations-design.md)) |
| Flat buffers / slices (`List<uN>`) & constant tables | **Done** | Passed as `(ptr, len)`, `prefix`/`suffix` without copying, `.rodata` tables via `R_X86_64_PC32` | Mutating a constant table (refused); keeping a pre-mutation snapshot of a modified buffer |
| SIMD vectors (`Lanes<uN, n>`) | **Done** | Explicit `Lanes` ops (128/256-bit) and plain-loop vectorization (`import native::vectors;`) | Word-counted lane loops, widening sums, AVX-512 ([vectors-in-the-source](vectors-in-the-source.md)) |
| Growable vectors (`RoomVec` / `Vec`) | **IR / Partial** | `RoomVec` over `Slots` compiles end-to-end in standalone binaries with Linux `Growing` heap | Unifying `Vec` / `RoomVec` / `VecAt` and retiring `Countable` leaks ([Q123](../questions.md#123-vector-unification--bounds-everywhere-design-round-replaces-116)) |
| Recursive heap ADTs (trees, ASTs, boxed nodes) | **Not yet** | `lib/native/owning` proves block/heap lowering (`InHeap`), but surface ADTs cannot live on the heap yet | Boxed / arena-backed recursive ADTs — **primary blocker for self-hosting `lib/k1` and compiling compilers/JITs** |
| IEEE 754 floating point (`f32`, `f64`) | **Not yet** | Rich verified library in `lib/std/float/` (binary floats + P3109, rounding, EFTs, `CReal` bridge) | `Ty::float` in IR, SSE2/AVX scalar & vector float ops in `lib/x86/Thread` and `lib/native/machine` |
| Arbitrary-precision `ℕ` / `ℤ` and range-refined words | **Not yet** | `ℕ` in runtime position is refused (use `u64` or generic `Natural<N>`) | Big-integer representation (tagged small-int + heap limbs) and range-driven lowering ([numbers-in-words](numbers-in-words.md), [widths](widths-design.md)) |
| Closures, function pointers, dynamic dispatch (`dyn`) | **Not yet** | Generic functions monomorphize at compile time; no runtime closure or indirect call op | Closure conversion, indirect `call reg`, vtables / defunctionalization |

### B. Language surface and control flow

| Capability | Status | Today | What is missing |
| --- | --- | --- | --- |
| `let`, `let mut`, `if`, `match`, `while`, `for` | **Done** | Single join-point IR (`Code`), nested loops, `foldr` loop lowering, bounds/index sums | Some early-exit (`break` / mid-body `return`) lowering gaps; dependent `match` arms |
| Calls, generics, recursion, tail calls | **Done** | Direct calls, generic monomorphization, self-recursion + tail-recursion-to-loop + sum-tail-call | Tail-call optimization across *distinct* routines (`jmp`); recursion inside `Standalone` `main` (blocked on stack-bound story) |
| Proof erasure & optimizer hints | **Done** | Proofs and types erased (`Passing::knows`); `Native::proved` & `Native::unguessable` feed optimizer | Automatic propagation of all in-scope decidable hypotheses without manual `proved(h)` |
| Surface references (`&T`, `&mut T`, returned borrows) | **IR / Partial** | `std::world` uses `&mut` for lent capabilities; place-ownership checker is proved in `lib/native/owning/check.hthr` | Elaborator & surface wiring for general `&T`/`&mut T`, returned borrows (incl. Rust slice lifetimes), and references inside structs ([ownership-k1-design](../language/ownership-k1-design.md)) |
| Constants in `main` | **IR / Partial** | Small literals work; arguments work | Large literal arguments (e.g. `sum_to(3000)`) force kernel evaluation and time out ([Q169](../questions.md#169-may-the-kernels-see-that-a-call-is-its-own-body-without-computing-it), [`constant-in-main-is-computed-by-the-kernel.md`](../../issues/constant-in-main-is-computed-by-the-kernel.md)) |
| Non-terminating / reactive programs (`partial fn`, servers) | **IR / Partial** | `for req in &mut input` works as a prefix-trace theorem over finite inputs; `CoTree`/`Eutt` proved in `std` | General `while` servers without finite-input framing ([Q67/Q150](../questions.md#67-what-does-a-program-without-an-end-mean)) |

### C. Optimizer and machine code generation

| Capability | Status | Today | What is missing |
| --- | --- | --- | --- |
| Proof-carrying e-graph optimizer | **Done** | Algebraic rules, user-registered theorems (`register`), range/guard elimination, LICM, strength reduction, division-by-constant, `--report` | Whole-function rules, loop fusion (`parse_decimal`), dead stores across labels/loops, `copy_bytes → rep movsb` recognition |
| Register allocation & instruction layout | **Done** | Heuristic plan + verified checker + spill-slot fallback (`needs_no_plan`), 64-byte loop alignment, `rep movsb`, vector reg allocation | Cross-call register preservation outside loops, fewer moves around syscalls, gap alignment between inner loops |
| Processor cost model | **IR / Partial** | `heather processor` measures host CPU into `processor.toml`; model proved separate from soundness ([processor-model-design](processor-model-design.md)) | Wiring `--processor` into optimizer decisions (`cmov` vs branch, unrolling, vector widths) ([`optimizer-infers-from-a-processor-model.md`](../../issues/optimizer-infers-from-a-processor-model.md)) |
| Target ISA levels & architectures | **IR / Partial** | x86-64-v1 (`cmov` + `sse2`) codegen; ELF64 specs/writers parameterized for `x86_64`, `aarch64` (4K/16K/64K), `riscv64` | x86-64-v2/v3/v4 (`popcnt`, `bmi2`, `avx2`, `aes-ni`, `sha-ni`), ARM64 machine model & backend ([arm-design](arm-design.md)), RISC-V64 backend |
| Dynamic code emission (JIT `RW → RX`) | **Not yet** | Rattle already models instructions as bytes in memory | `mprotect` (`RW → RX`) in `lib/x86/Thread/Linux.hthr`, W^X code-buffer ownership, indirect `call reg` to freshly emitted bytes |

### D. Memory, OS interface, and concurrency

| Capability | Status | Today | What is missing |
| --- | --- | --- | --- |
| Heap memory (`Growing` / fixed room / arena) | **Done** (standalone) | `mmap` (`MAP_FIXED_NOREPLACE`), `Slots`/`RoomVec`/`Heap`, non-vacuous `Out_of_room`, allocation counting (`Watched`) | Heap allocation inside exported `.o` functions (needs allocator capability in FFI ABI), `mremap`/`munmap`, heap at known address ([`native-heap-at-a-known-place.md`](../../issues/native-heap-at-a-known-place.md)) |
| Linux syscalls (`lib/x86/Thread/Linux.hthr`) | **Partial** | `read`, `write`, `close`, `openat` (`O_RDONLY\|O_CLOEXEC`, `O_PATH\|O_CLOEXEC`), `mmap` (anon RW `MAP_FIXED_NOREPLACE`), `fcntl(F_GETFD)`, `clock_gettime`, `exit_group` | Writable files (`O_WRONLY`/`O_CREAT`), directories (`getdents64`), `mremap`, `munmap`, `mprotect`, sockets/network/poll, process spawn/signals |
| Multi-threading & atomics | **Not yet** | Single-threaded `Undisturbed` model | Thread spawn (`clone`), locks/mutexes ("whoever holds a lock reasons as if alone"), atomic ops & weak memory models (TSO / ARMv8) |

### E. Binary formats, ABI, and foreign interop

| Capability | Status | Today | What is missing |
| --- | --- | --- | --- |
| ELF64 emission & general parsing | **Done** | `.o` (`ET_REL`), `.a` (`ar`), `ET_EXEC`, static PIE (`ET_DYN`), `.rodata`/`.data`/`.bss`, `SHT_RELA`, `PT_NOTE`/`SHT_NOTE`, `Elf::Raw` verified against 68+ corpus fixtures ([elf-design](elf-design.md)) | Unifying `heather run f args` onto `Standalone` (closes last Rust CLI I/O trust gap), dynamic `.so` / `PT_INTERP` |
| C99 & Rust FFI export | **Done** | Proved C99 `.h` (`header_abi_sound`), proved Edition 2024 Rust `--rust` (`rust_abi_sound`), multi-`.o` `--extern` (`compose_exported`) | C return types > 2 registers (hidden sret pointer), returning borrowed Rust slices with lifetimes, C++ ABI |
| Calling foreign C functions (`extern fn`) | **Not yet** | Multi-`.o` `R_X86_64_PLT32` + `ExportedWithExterns` plumbing exists for Heather-to-Heather | Surface `extern fn` syntax, `[presumed]` contract tracking, soundness boundary ([`c-functions-are-axioms.md`](../../issues/c-functions-are-axioms.md), [trust-base §4](../trust-base.md#4-axioms-and-external-boundaries)) |
| Verifying foreign compiled code (C / Rust / V8) | **Not yet** | `Elf::Raw` parses foreign ELF64; Rattle models x86-64 | Lifting foreign x86 bytes into `lib/x86/Thread` contracts ([`foreign-code-checked-properties.md`](../../issues/foreign-code-checked-properties.md)) and/or routing a clean C subset through `lib/native` |
| Debug & unwind metadata | **IR / Partial** | `ExtraSection` format passthrough accepts `.eh_frame`, `.comment`, `.debug_*` | Emitting `.eh_frame` CFI and DWARF `.debug_line` tables from compiler frames |

### F. Verification, scaling, and trust ceilings

| Ceiling | Current state | What removes it |
| --- | --- | --- |
| **Per-routine compilation wall (~100 IR ops / 100M steps)** | `heather build` evaluates `lib/native` *inside `k1-arena`*'s kernel interpreter (~1M steps/op) | Compiling `lib/native` natively (self-hosting / verified native evaluator) so running the compiler takes milliseconds instead of kernel steps |
| **Build startup latency** | Opening/hashing `lib/native` + `lib/x86` dominates small builds (~1.5–4s; first build ~1 min) | Persistent pre-opened library state + compiled compiler + avoiding re-loading proofs of compiler rules |
| **Single fast kernel for full machine proofs** | ELF/ABI/archive format specs replay 100% in `crates/k1` (0 unfinished), but full x86/machine-code proofs rely on `k1-arena` alone | A second fast kernel — ideally `lib/k1/kernel` compiled natively and proved sound ([k1-self-hosting-plan](../kernel/k1-self-hosting-plan.md)) or a faster Lean checker |
| **Exact statement inspection** | No CLI command prints the exact kernel statement without computing or stripping ([trust-base gap #3](../trust-base.md#known-gaps-most-important-first)) | A dedicated `heather inspect` printer guaranteed never to unfold, beta-reduce, or hide arguments |

---

## 3. Closing the expressiveness gap with Rust and Lean

To represent **everything Rust can** and **everything Lean can** — cleanly, without source-rewriting hacks, and at full native speed — five foundational unlocks matter most (roughly in dependency order):

1. **Ownership & unified containers in the surface language (`nc-ownership` + Q123):**
   Wire `lib/native/owning` into the elaborator so `&T` and `&mut T` are ordinary values (returnable, storable, borrow-checked with zero lifetime annotations inside bodies), settle `Vec` without leaking `u64` capacity bounds into user proofs, and allow exported `.o` functions to take an explicit allocator capability.
2. **Heap-allocated recursive ADTs and custom representations (`representations-design.md`):**
   Compile boxed/arena-backed trees, ASTs, and tagged/niche-packed layouts cleanly from ordinary Heather `inductive` types. This unlocks Rust-grade systems data structures *and* compiling Heather's own frontend/kernel (`lib/k1`) and native compiler (`lib/native`).
3. **Self-hosted native execution of the compiler & tactics (`nc-itself` / `self-compiler`):**
   Once `lib/native` compiles itself (and Design 6 tactics run natively), compilation stops hitting the kernel's 100M-step interpreter ceiling, build times drop into sub-second territory, and large real programs (compilers, interpreters, JITs, servers) become practical.
4. **Floats, closures/indirect calls, and OS/JIT syscalls:**
   Add IEEE `f32`/`f64` (scalar + SIMD) for scientific computing and ML; closures/indirect calls (`call reg`) + `mprotect` (`RW → RX`) for higher-order functional code and verified JITs (e.g., V8); writable files, directories, sockets, and lock-based concurrency for real systems software.
5. **Clean foreign boundaries (`extern fn` + foreign lifting + future `extern Lean`):**
   Allow incremental adoption inside existing C/C++/Rust codebases with explicit `[presumed]` System Contracts that never corrupt pure mathematics, and upgrade `[presumed]` clauses to `[checked]` piecemeal as foreign components are replaced or verified.

---

## 4. Where detailed docs live

| Topic | Owning document |
| --- | --- |
| Overall native compiler architecture & open questions | [docs/native/compiler-design.md](compiler-design.md) |
| ELF64 objects, PIE, archives, C99/Rust ABI, contracts | [docs/native/elf-design.md](elf-design.md) |
| Ownership & references in the new compiler | [docs/language/ownership-k1-design.md](../language/ownership-k1-design.md) |
| Heap memory & OOM promises | [docs/native/memory-design.md](memory-design.md), [docs/native/program-memory.md](program-memory.md) |
| Custom data representations & tagged layouts | [docs/native/representations-design.md](representations-design.md) |
| Outside world (`std::world`) & `main` capabilities | [docs/language/outside-world-design.md](../language/outside-world-design.md) |
| SIMD / vectors in source | [docs/native/vectors-in-the-source.md](vectors-in-the-source.md) |
| Processor model & optimization heuristics | [docs/native/processor-model-design.md](processor-model-design.md) |
| Self-hosting ladder (`lib/k1`) | [docs/kernel/k1-self-hosting-plan.md](../kernel/k1-self-hosting-plan.md) |
| Trust base, axioms, and external boundaries | [docs/trust-base.md](../trust-base.md) |
| Benchmarking plan (generated code + toolchain) | [work/benchmarks.md](../../work/benchmarks.md) |
