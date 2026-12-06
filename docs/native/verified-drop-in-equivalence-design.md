# Verified Drop-In `.o` Replacements & Binary Equivalence Design

Status: **stages D0–D3, D2b and D3-loops landed; D5's explorer (`heather audit-obj`) landed** (2026-12-06, §6.1); D4 open.
Builds on: `docs/surveys/foreign-binaries-survey.md` (2026-11-11, owner
`issues/foreign-binary-contracts.md`), `docs/native/owned-native-cli.md`, and
`docs/native/owned-ergonomics-and-magick-roadmap.md`.

## 1. Problem & Core Insight

Replacing C libraries or OS components (such as parts of Linux, musl, zlib, or
OpenSSL) with formally verified Heather code usually hits a classic dilemma:

- **Formalizing ISO C** (CompCert / Cerberus style) is a multi-year swamp of UB
  corners, strict aliasing, pointer provenance, compiler barriers, and GCC
  extensions — and Linux doesn't even follow ISO C; it follows whatever GCC or
  Clang emits for x86-64 under kernel flags.
- **Pure binary decompilation** sidesteps C, but produces unreadable `-O2`
  control-flow graphs that nobody wants to maintain or evolve as source code.
- **Naive C-to-`unsafe` translation** (`c2rust` style) preserves readable C
  structure, but keeps raw pointers and gives zero memory-safety or behavioral
  proofs.

### The Two-Anchor Architecture

Separate **code readability & licensing** from **semantic truth**:

1. **Source anchor (clean-room, maintainable Heather):**
   Write (or translate via an untrusted Clang-AST translator / human / agent) a
   clean, idiomatic MIT/Apache Heather implementation (`owned fn`) against a
   clean mathematical specification `Spec`, plus a thin C-ABI adapter matching
   the target library's calling convention and struct layout. Compile it via
   `heather compile-owned --asm` to a drop-in System V `.o` with an
   unconditional zero-axiom `EndToEnd` certificate (`spec_world.hthr`,
   `owned_spec.hthr`).
2. **Truth anchor (x86-64 `.o` bytes):**
   Compile the original C with the real target compiler (e.g. `gcc -O2 -g -c`)
   to `foreign.o`. Verify **behavioral refinement** directly against
   `foreign.o`'s x86-64 machine bytes inside Heather's existing `MachineStep`
   model (`x86_64_stack.hthr`).

Every untrusted component — the C→Heather translator, ELF disassembler, DWARF
hint reader, CFG builder, trace aligner, and invariant guesser — sits **outside
the kernel**. Only the kernel-checked theorem counts.

### Why Modular Core + Thin C-ABI Wrappers Matters

- **Clean licensing:** The core algorithms (`sha256`, `crc32`, `sort`,
  `memchr`, `rbtree`, parsers) live as clean-room MIT/Apache Heather modules
  stated against public mathematical specs. Only thin, replaceable ABI shims
  know about Linux's or OpenSSL's quirky struct layouts.
- **Reuse across ecosystems:** Once Heather has a verified `SHA256` or `CRC32`
  core, swapping it into Linux, musl, zlib, or a Rust crate is just a new
  10-line `owned fn` wrapper + ABI check, not a rewrite of the algorithm or its
  proof.
- **Works on closed-source binaries too:** Because the truth anchor is
  `foreign.o` (or a shared-library symbol), the same machinery applies when C
  source is unavailable or legally restricted.

---

## 2. What Changed Since the Nov 2011 Survey (`8f47103` → `f938332`)

`docs/surveys/foreign-binaries-survey.md` established that `MachineStep` is
already a compiler-independent semantics over raw memory bytes and proved a
GNU `as` function's `Site::Returns` contract. Six foundations that were missing
then are now on `master`:

| Foundation | Where on `master` | Role in this design |
|---|---|---|
| Unconditional `owned fn` `EndToEnd` certs | `lib/lang/ownership/spec_world.hthr`, `owned_spec.hthr`, `crates/cli/src/owned.rs` | Side B (`heather.o`) is already proved from Heather source to x86-64 bytes with zero axioms. |
| Certified `owned fn` linking & drift gate | `crates/linked/generated/OWNED.tsv`, `scripts/linked` | Template for drop-in `.s`/`.o` artifact generation and CI verification. |
| Native Rust blackboard + `cs_grind` + registries | `crates/elab/src/blackboard.rs`, `lib/std/tactic/solver_*.hthr` | Fast automated congruence, ADT inversion, frame laws, and `Bool`/word reflection for per-block & per-cutpoint VCs. |
| Zero-overhead failure counterexamples | `crates/elab/src/counterexample.rs` | Powers CEGAR loop-invariant refinement *and* prints concrete bug reproducers when `foreign.o` diverges from `Spec`. |
| Proved `EGraph::add_den` & `ematch_at` | `lib/std/data/egraph.hthr` | Verified algebraic/bitvector equivalence simplification inside Heather itself. |
| Nested loops, `&mut u64`, `disp32` frames, `while invariant` | `examples/owned-native/nested.hthr`, `x86_64_stack.hthr` | Real multi-loop imperative kernels (`uf_union`, `sort_u64`, `lex_tokens`) now compile and certify cleanly. |

---

## 3. Formal Statement: Refinement Under `Pre`, Not Syntactic Equality

Two `.o` files compiled by GCC and Heather will almost never share register
allocations, stack frames, instruction schedules, or even identical loop
structures — and on undefined/out-of-bounds inputs we *want* the Heather
replacement to be safer, not bug-for-bug identical.

### 3.1 Ingestion & Trust Boundary

Reading `foreign.o` follows Myreen's **Decompilation into Logic** pattern and
`docs/surveys/foreign-binaries-survey.md` §0.2:

1. An untrusted ELF reader extracts the raw byte sequence `B_f` for symbol `f`
   (plus relocation entries / SHA-256 digest of `foreign.o`) and proposes a
   structured `Prog` (`x86_64_asm.hthr`).
2. **Encoder check (in the kernel):** `assemble(no_fills(), prog, …) = B_f` by
   evaluation. Going through the *encoder* rather than `decode_step_form`
   guarantees soundness even where the decoder is partial (the Nov 11 probe
   caught `decode_step_form` misreading `lea` as a store). If an instruction is
   unmodeled or bytes fail to match, ingestion cleanly refuses — zero silent
   unsoundness.
3. **Trusted base:** `MachineStep` (the x86-64 model) + the premise that
   `B_f` is the resident byte slice of `foreign.o` symbol `f` (pinned by hash).

### 3.2 Directional Refinement (`Refines`)

For a precondition `Pre(regs, mem)` (capturing pointer validity, `Span::Disjoint`
aliasing requirements, buffer lengths, alignment, and non-overflow bounds) and
an observable post-relation `Obs(s, t)` (return register `RAX`, callee-saved
registers `Kept`, and modified `Wrote` memory spans):

```
Refines(Pre, B_foreign, B_heather) :≡
  ∀ s, Pre(s) →
    (∃ t_f, Runs(B_foreign, s, t_f)) →
    ∃ t_h, Runs(B_heather, s, t_h) ∧ Obs(s, t_f) = Obs(s, t_h)
```

Plus the **standalone safety/footprint side-properties** on `B_heather` (proved
once by `owned fn` + `EndToEnd`, independent of `B_foreign`):
- **Memory safety & footprint:** `Wrote(lent_mut_spans)`, `ReadsOnly(lent_spans)`,
  `Kept(callee_saved)`, bounded stack depth (`LowerProgramSpends`).
- **Aliasing contract:** exact `Span::Disjoint` / read-only / `&mut` separation
  exported directly from the `owned fn` signature.
- **Safer outside `Pre`:** where `B_foreign` faults, reads OOB, or wraps
  unsafely (outside `Pre`), `B_heather` is free to reject cleanly or clamp
  safely, while still satisfying `Refines(Pre, B_foreign, B_heather)` on every
  valid input.

Where a foreign component is a whole stateful library (e.g. a crypto context or
Linux subsystem), functions group under a **component namespace with an
abstract state model** and per-function `refines` theorems (per
`docs/surveys/foreign-binaries-survey.md` §13.2).

---

## 4. Two Verification Modes

### Mode 1: Spec-in-the-Middle (Clean-Room Libraries & Drop-In Wrappers)

Best for: **crypto (`sha256`, `chacha20`, `poly1305`), checksums (`crc32`,
`adler32`), string/memory (`memchr`, `strcmp`), sorting, compression, parsers,
data structures.**

```
              Spec (clean mathematical Heather spec)
                 ▲                           ▲
     heather_spec│(already proved            │foreign_spec (Decompilation into
    by EndToEnd +│ by cs_grind/induct)       │ Logic + Wp + cs_grind/bv_decide)
                 │                           │
        heather_wrap.o                   foreign.o (GCC -O2)
                 └─────── 1-line transitivity ───────┘
```

- **Why it scales:** Never compares two different optimized assembly loops
  instruction-by-instruction (e.g. GCC's unrolled/table `crc32` vs Heather's
  `owned fn`). Both sides meet the same clean `Spec`; equivalence under `Pre`
  is 1-line transitivity.
- **Pattern provenance:** Galois SAW / Macaw and AWS `s2n-bignum` (HOL Light).
- **Licensing bonus:** Your Heather core + `Spec` never touches foreign source.

### Mode 2: Direct Product-Program Refinement + CEGAR (Quirky OS / Closed-Source Code)

Best for: **Linux-specific OS helpers with no clean textbook spec, legacy C
with subtle undocumented edge cases, or closed-source binaries.**

When no independent `Spec` exists (or `foreign.o` *is* the de facto spec),
build a **product program** automatically — without requiring an LLM in the
verification loop:

1. **Decompile both `.o`s into guarded-step CFGs** (`Prog` / `Wp` blocks,
   kernel-checked via `assemble(prog) = bytes`).
2. **Data-Driven Cutpoint Alignment (DDEC / Semantic Program Alignment):**
   - Run a concrete test corpus (random + boundary inputs: `0`, `1`, `n-1`,
     `u64::MAX`, overlapping/adjacent spans) in lockstep on both `.o`s.
   - Match entry, loop headers, and exits whose concrete states correlate
     (even when one loop is unrolled or schedules instructions differently).
   - Infer candidate cutpoint simulation invariants `I(s_f, s_h)` (register
     equalities, affine offsets `r_f = r_h + c`, memory-span equalities
     `mem_f[a..a+k] = mem_h[b..b+k]`) directly from the concrete trace matrix.
3. **Kernel-Checked Discharge + CEGAR Loop:**
   - Hand each aligned cutpoint transition `I(s_f, s_h) → I(s_f', s_h')` to
     `cs_grind` + `bv_omega` + `bv_decide` (with `egraph.hthr` normalization).
   - If a VC fails, run `counterexample.rs`:
     - **Spurious invariant:** the concrete witness still gives equal final
       outputs on both `.o`s → add the witness to the trace set, drop or weaken
       the false candidate invariant, and iterate.
     - **Real divergence / missing precondition:** the witness makes `foreign.o`
       and `heather.o` genuinely disagree (or makes `foreign.o` fault/OOB) →
       either strengthen `Pre` (documenting a hidden caller requirement) or
       flag a **real bug in `foreign.o`** with a minimal concrete reproducer!

---

## 5. The Verification Explorer & Upstream Bug-Hunting Loop

Running Mode 1 / Mode 2 across a directory of compiled `.o`s (e.g. `linux/lib/`,
`linux/crypto/`, `musl/src/string/`) produces an automated per-function ledger:

| Status | Meaning | Actionable Output |
|---|---|---|
| **Green (Drop-In Verified)** | `Refines(Pre, foreign.o, heather.o)` proved (zero axioms), `Pre` matches documented API, memory safety & aliasing proved. | Ready to swap `heather.o` directly into the build / QEMU kernel. |
| **Yellow (Hidden Assumption)** | Proved equivalent *only* under a stronger `Pre` than documented (e.g. `len < 2^31`, non-overlapping spans, 8-byte alignment). | Audit callers against `Pre`; keep `heather.o` safely guarded outside `Pre`. |
| **Red (Divergence / Bug Found)** | Concrete `counterexample.rs` witness where `foreign.o` faults, overflows, or disagrees with `Spec`. | Fix in verified `heather.o` **and** export minimal C reproducer for upstream bug report. |
| **Gray (Unmodeled Opcode / Timeout)** | `foreign.o` uses an x86-64 form not yet in `x86_64_stack.hthr` (e.g. `cmov`, `rep movsb`, SSE), or search timed out. | Automatically ranks which single missing x86 opcode unlocks the most gray functions next! |

That "Gray opcode census" closes the feedback loop: every x86-64 form you add
to unblock 30 gray Linux functions simultaneously upgrades Heather's own
compiler backend.

What `heather audit-obj` (§6.1, D5) implements of this table today: **Green**
as *Proved drop-in* (a declared proof module checked with `--deny-axioms`
over the bytes; Yellow is the same class, its precondition read off the
claim), **Gray** with its census, and a class the table above lacks,
*Lifted (bytes only)*: the encoder check holds, so the model steps the
bytes, and nothing is proved of what they compute. Red waits for
concrete-run witnesses on loops.

---

## 6. Staged Implementation Plan

Each stage is self-contained, zero-axiom, and immediately demonstrable:

- **Stage D0 — Pure Drop-In Verified `.o` Swap-In (No Foreign Decoding Needed):**
  Compile 2–3 clean MIT/Apache `owned fn`s (`crc32`, `sha256` compress,
  `memchr` / `sort_u64`) via `heather compile-owned --asm` with thin C-ABI
  wrappers + behavioral proofs (`Spec` + unconditional `EndToEnd`), assemble to
  `.o`, and link them into a real C test harness (and optionally a minimal
  Linux kernel module / QEMU test build) replacing the C `.o`s.
  *Proves the ABI, linker, and swap-in story end-to-end on day 1.*

- **Stage D1 — ELF `.o` Ingestion & Encoder-Checked Lifting:**
  Build a small tool (`heather lift-obj <foo.o> <sym>`) that reads an ELF `.o`
  symbol's bytes + SHA-256, disassembles into `x86_64_asm::Prog`, and emits a
  Heather module proving `assemble(prog) = bytes` by evaluation (refusing
  honestly on any unmodeled opcode). Pin with a `gcc -O2 -c` leaf function
  (extending the Nov 11 GNU `as` probe).

- **Stage D2 — GCC Integer x86-64 Opcode Pack:**
  Driven strictly by a real opcode census of `linux/lib/` + `musl/src/string/`
  compiled with `gcc -O2 -c`: add the top missing integer forms (`lea` with
  base+index*scale+disp, `cmovcc`, `movzx`/`movsx`, `test`, `xor r, r` zeroing,
  narrow 8/16/32-bit ALU/memory operands) to `x86_64_stack.hthr` +
  `x86_64_step_forms.hthr` + `linux_x86_64_wp.hthr`.

- **Stage D3 — Mode 1 End-to-End Prototype (`foreign.o ⊑ Spec ≈ heather.o`):**
  Take one real GCC `-O2` leaf `.o` (candidate: `memchr`, `adler32`, or
  `crc32` byte-at-a-time), ingest via D1, prove `foreign.o ⊑ Spec` using
  `Wp` + `cs_grind` + `bv_omega`, and derive `Refines(Pre, foreign.o, heather.o)`
  by transitivity with zero axioms. Add a deliberately mutated `foreign_buggy.o`
  negative control and verify `counterexample.rs` surfaces the concrete bug!

- **Stage D4 — Mode 2 DDEC Trace Alignment + CEGAR Refinement:**
  Implement concrete lockstep trace collection + candidate cutpoint/invariant
  inference (register equalities, affine offsets, memory-span frames) +
  `cs_grind` / `bv_omega` / `bv_decide` verification + `counterexample.rs`
  CEGAR loop. Test on two differently compiled / differently structured loops
  (e.g. GCC `-O2` unrolled vs naive `owned fn`).

- **Stage D5 — Directory Explorer & Linux Swap-In Showcase:**
  Batch runner over a corpus of `.o` files producing the Green/Yellow/Red/Gray
  report + missing-opcode ranking, paired with a reproducible QEMU Linux / C
  library demo running swapped-in verified Heather `.o` modules.

### 6.1 Progress

**D0 (landed 2026-12-05).** `examples/owned-native/dropin.hthr` holds
`memchr8(s, c, n)`, a byte scan that answers the first `c` below `n` (or
where it stopped: `n`, or `s`'s length), proved against a recursive
specification `first_index(s, c)` with no axioms: `memchr8_found` (where
`first_index < n`, the answer is it) and `memchr8_absent` (otherwise the
answer is `n`), for any list whose length fits a word; `first_index_hit`,
`first_index_least` and `first_index_miss` say it is the least index
holding `c`. `compile-owned --asm` certifies it through `EndToEnd` (134
bytes, two routines). `crates/cli/tests/native_dropin.rs` assembles that
`.s` and `sort_u64`'s (`nested.hthr`) with GNU `as` into ordinary ET_REL
objects, links them behind a ten-line C adapter with libc's own signature
(`void *memchr(const void *, int, size_t)`, the executable's definition
interposing on libc's), and runs plain C that calls `memchr` against a C
reference (20 000 random cases, a counter in the adapter proving the calls
reached it) and `sort_u64` against `qsort`. The adapter and the `.s` shim
(callee-saved pushes, the narrow-word clear, the stack floor) are outside
the proof, as `docs/native/owned-native-cli.md` §4 says.

What D0 does not give yet: `EndToEnd`'s precondition is `spec_pres`, not
the surface's, so "the `.o` computes `first_index`" is the composition of
`memchr8_found`/`memchr8_absent` with `EndToEnd` at the program's
specification, written by a reader rather than stated as one theorem
(issues/owned-behavioral-proof-ergonomics.md item 4). CRC-32 and SHA-256
cores are not added: `schedule` (kernels.hthr) is SHA-256's message
schedule and certifies, but no specification is proved of it here.

**D1 (landed 2026-12-05).** `heather lift-obj <file.o> <symbol> [-o
out.hthr]` (`crates/cli/src/lift_obj.rs`) reads an ELF64 object's symbol
table, takes the symbol's bytes from its section (refusing an undefined or
non-executable symbol, size 0, or any relocation landing in it, with its
offset), and digests the object and the bytes with SHA-256. An untrusted
decoder proposes an `Asm` item per instruction, checked against its own
mirror of the library's encoder: bytes no modelled form starts with
(LEA, CMOVcc, PUSH, ENDBR64, a 32-bit operation, …) and a modelled
operation in an encoding the model does not write (`8b /r` for `mov r, r`,
a byte store without REX) are refused naming the byte offset and the bytes;
so is a jump that leaves the symbol or lands inside an instruction. The
module it writes states the bytes and the proposed `Prog` (instructions
joined into blocks, cut where a jump lands; a block that divides is
`Guarded`) and proves `<p>_lifted: assemble(no_fills(), <p>_prog(), Nil) =
<p>_bytes()` by `refl`, through the encoder, never `decode_step_form`. A
program that is one register block and a `ret` (no division, no write to
RSP) also gets its contract `<p>_returns`: `Site::Returns` over any memory
model and origin, by `Site::returns_by` over `Site::moves_block`, with the
register effect `<p>_regs` (the block's execution as a function of the
registers) and memory untouched; a caller reduces `<p>_regs` by `refl`.

`crates/cli/tests/native_lift_obj.rs` pins it: GCC 13's `-O2
-fcf-protection=none` `mix` (`(a ^ b) - (a & b)`, `mov/and/xor/sub/ret`)
lifts with its contract and checks with `--deny-axioms`, a client
theorem reducing RAX to `(rdi ^ rsi) - (rdi & rsi)` and RBX/RBP/R12 kept; a
changed byte of the literal is refused at `mix_lifted`; GCC's `add2` is
refused at offset 0 for its LEA (the survey's §3.2 finding, now a
diagnostic), as is `8b c7`; and one GNU `as` function holding every form
the model has (51 items: every register form, the immediates, the shifts,
SETcc, BSWAP, MUL/DIV, word and byte loads and stores, the stack slots,
short and near JCC/JMP, CALL, SYSCALL, RET) lifts and checks, so the
mirror encoder agrees with GNU `as` and with `x86_64_asm`'s on all of them.

Seen on the way, for D2: Ubuntu's GCC emits `endbr64` first by default;
GCC zeroes with `xor eax, eax` and moves small constants with `mov eax,
imm32` (no REX, which the model's `MovRI32` always writes), loads bytes
with `movzx eax, byte [rdi]` (no REX.W), and adds with `lea`. The refusals
name each by offset, which is the per-function input D5's gray-opcode
census wants. D2 (below) turns all but the memory `movzx` into lifts.

**D2 (landed 2026-12-05).** The census here is small and direct: eighteen
GCC 13 `-O2` leaves with Ubuntu's default flags (min/max/clamp, saturating
and absolute difference, a zero test, a bit select, LEA arithmetic, the
32-bit truncation and sign extension, a byte load). Every one but the byte
load now lifts with its contract and checks with `--deny-axioms`. The
model (`x86_64.hthr`) gains eleven `Instruction` constructors, each in the
GNU assembler's encoding: `Endbr64`; `Lea` over `LeaAddress`
(`[base + index*scale]`, with a disp8 or disp32, and `[base + disp8/32]`;
an index of RSP is no index, and the operand types exclude the encodings
that mean something else, RBP/R13 as a mod-00 SIB base and RSP/R12 as a
ModRM base); `Cmov` on all sixteen conditions; `Alu32Low` (MOV, ADD, SUB,
AND, OR, XOR, CMP, TEST between EAX–EDI with no REX, zero-extending the
result) and `MovRI32Low`; `TestRI32`, `Test32RI` and `TestRI8` (the
accumulator's short forms by register); `ExtendRex` and `ExtendLow`
(MOVZX/MOVSX of a byte or word into 32 or 64 bits; with no REX the byte
sources of codes 4–7 are AH–BH, modelled); and `Movsxd`. A form whose REX
is optional takes an operand type that cannot need one (`Gpr32Low`,
`LowByteGpr`) or is written per register, so every constructor has one
encoding and `canonical_bytes_unique` still follows from the decoder.

The exact decoder stays complete: the new forms are read last, by
`decode_foreign` (`foreign_propose` reads fixed byte positions loosely,
`foreign_form` keeps a proposal only if its encoding is a prefix of the
bytes, and `decode_foreign` only if it is exactly them), so its
completeness is one theorem per constructor over field round-trips
(`foreign_propose_complete`), and nothing the older decoders accepted
moves. The older decoders had to stop over-reading (a decoder that
ignored an opcode bit read `0f b6` as SETcc, and `decode_step_form` read
GCC's LEA as a store; each now checks its opcode), and the step-form
decoder takes the same new forms after the emitted ones, with
`ordinary_form_complete` extended. Semantics: flags as the SDM gives them
(`add_flags32`, `sub_flags32`, `logic_flags32/8`), `reads_defined`,
`erase_normal_commute`, and the block, kept-register and inventory
classifications (`x86_64_block`, `x86_64_kept`,
`function_ir_compile_tests`' clause 9 inventory, now 37). `lift-obj`
mirrors each form and proposes it, so its refusal list is now RIP-relative
or base-less LEA, CMOVcc on 32 bits, memory MOVZX/MOVSX, 32-bit operations
on R8D–R15D, and the 8B/03/… register encodings it names as non-canonical.
`crates/cli/tests/native_lift_obj.rs` pins GCC's `add2` (its register
effect is `rdi + rsi` by `refl`), `max_u64`, `sat_sub`, `is_zero` and
`sel_bit`; `byte_of` refused at the `movzx` after `endbr64` (offset 4);
and one GNU `as` function with all 94 forms the model has.

**D3 (landed 2026-12-05).** Mode 1 at its smallest:
`examples/owned-native/mode1.hthr` states `max_spec(a, b) = if b < a { a }
else { b }`, an `owned fn max_u64` that meets it (`max_u64_meets_spec`,
`refl`), and `max_spec_by_borrow`, the specification as a machine reads it
(a select on `!CF` of `cmp b, a`, `by bv_decide()`). `native_lift_obj.rs`
(`lift_obj_mode1_meets_the_owned_fn`) compiles C's `a > b ? a : b` with
`gcc -O2 -c`, lifts it, and appends the Mode 1 theorems: `c_max_meets_spec`
(the object's RAX is `max_spec(rdi, rsi)` for any register file, `by
bv_decide()` on the register effect itself: the reader spells `read_gpr(Rax,
…)` through the block's writes to the CMOV's select on `condition_holds(AE,
sub_flags(…))` and reads CF as `<`), `c_max_is_owned` (one `trans` through the
specification), and `c_max_refines`, the drop-in statement over any memory
model and load address: entered with a return address, GCC's bytes return
to it with RAX the `owned fn`'s answer on RDI and RSI, RBX, RBP and
R12–R15 kept, and memory untouched. It checks with `--deny-axioms`. The
negative control compiles `a < b ? a : b` instead (one byte differs:
CMOVBE for CMOVAE): it lifts, its bytes check, and `bv_decide` refuses
`c_max_meets_spec`. The witness is found, not written: the claim at
arguments (`c_max_at(a, b) = max_spec(a, b)`) is refused too, `bv_decide`
declining it (CMOVBE's ZF is `is_zero_bits` of the difference, read bit by
bit, which blasts the subtractor once per bit, past its budget:
issues/bv-decide-shared-subcircuits.md), and the refusal carries
`counterexample.rs`'s counterexample, found by evaluating small values in
the kernel's evaluator (`a = 1, b = 0`: the object answers 0, the
specification 1). The test reads it off the refusal and builds
`c_max_refuted`, the statement that the object does *not* meet the
specification for every register file, at the register file holding it:
each side computed by `refl`, the two numerals apart by `bv_decide`. It
checks, and with the two answers swapped it is refused.

The Heather side compiles and certifies: `heather compile-owned
mode1.hthr max_u64 --asm max_u64.s` places one routine of 21 bytes and
kernel-checks its `EndToEnd` certificate (about ten minutes on a
cold cache, so no test runs it).

What D3 does not give yet. The Heather side is the `owned fn`'s meaning,
which `compile-owned` certifies its bytes against through `EndToEnd` at the
specification world (D0's limitation above), so "the two objects agree" is
the composition of `c_max_refines` with that certificate, written by a
reader, not one theorem over two byte strings. The counterexample comes
from bounded evaluation, not from `bv_decide`'s own model, until the
blaster shares a word read bit by bit. The leaf is straight-line; a looping foreign function
(`memchr`, `adler32`) needs its loop's invariant through `Wp`
(`linux_x86_64_wp.hthr`, whose blocks run any modelled instruction, D2's
included), which no generated contract states yet.

**D2b (landed 2026-12-05).** GCC's byte scans. A census of GCC 13 `-O2`
byte loops (a checksum, a search, a count, a whitespace skip, a signed sum,
`byte_of`) found three missing families, now modelled in GNU `as`'s
encodings with `canonical_bytes_unique` and decoder completeness kept:

- *Byte memory operands* (`x86_64_memory_operand.hthr`): `MemoryForm` is
  MOVZX/MOVSX r32 from a byte (`0f b6/be /r`), and CMP of a byte with a
  byte register (`38 /r`) or an imm8 (`80 /7 ib`), over `MemAddress`:
  `[base]` (`PlainBase`, the registers mod 00 reads without a SIB byte or
  RIP) or any `LeaAddress` (`[base + index*scale]`, `[base + disp8/32]`,
  both). A REX without W is written exactly when a register needs one, so
  each form has one encoding. A step reads one byte, present below the
  canonical boundary (`MemoryStep`), writes a register or the flags
  (`sub_flags8`), and is an emitted step (`EmitMemory`,
  `x86_64_fetched_code`), so `FetchedStep` and the residency lemmas apply
  unchanged. The fetched-step decoder reads the forms in a third layer
  after the emitted and foreign ones (`decode_memory`,
  `memory_form_complete`), so no earlier completeness proof moves; it also
  stopped reading a REX'd `38 /r` as a store. `Site::moves_memory` runs one
  at a label.
- *32-bit operations on R8D–R15D* (`Alu32Rex`): MOV/ADD/SUB/AND/OR/XOR/
  CMP/TEST under a REX without W, MOV of a register to itself in `8b /r`
  (`89 /r` is `MovSelf32`), as foreign forms.
- *`.p2align`'s NOPs* (`Nop`, 1–11 bytes, `66 90` through
  `66 66 2e 0f 1f 84 00…`), a register step that changes nothing.

`lift-obj` proposes all three (a memory form as the piece
`asm_memory(form)`, which breaks a block like any non-register item), and
`native_lift_obj.rs` pins `byte_of` and the five GCC loops lifting and
checking with `--deny-axioms`, and the every-form GNU `as` function grows
by sixteen memory forms, five `Alu32Rex` and the eleven NOPs. Still
refused, by offset: word MOVZX/MOVSX and MOVSXD from memory, a RIP-relative
or base-less operand, ADC/SBB (GCC's `count_zero` uses `adc rax, 0`), and
memory operands of the 64-bit ALU.

**D3-loops (landed 2026-12-05).** A looping foreign object meets an
`owned fn`'s specification. `examples/owned-native/mode1_loop.hthr` states
`byte_sum` (the bytes' sum wrapping at 64 bits, a right fold), an `owned
fn sum_bytes` (a `for` loop, a left fold) and `sum_bytes_meets_spec`.
GCC 13's `-O2` `sum_bytes` (`test rsi, rsi; je; add rsi, rdi; xor eax,
eax; nop; L: movzx edx, [rdi]; add rdi, 1; add rax, rdx; cmp rdi, rsi;
jne L; ret`, and a second `ret` for no bytes) is proved by
`crates/cli/tests/fixtures/lift_obj/c_sum_mode1.hthr` over the module
`lift-obj` writes: `c_sum_returns`, a `Site::Returns` contract over any
memory model and load address, entered with `xs` readable at RDI
(`Readable`) and its length in RSI, returns `byte_sum(xs)` in RAX, RBX,
RBP and R12–R15 kept and memory untouched; `c_sum_refines` restates it at
the `owned fn`'s answer. The loop is an induction on the bytes after the
one RDI is at, its invariant RDI = the next byte, RSI = the end and RAX =
the sum so far (`c_sum_loop`); the CMP's ZF is `eq_bit` (`zero_bits_sub`),
and RDI meets RSI only at the end because a readable span ends below the
canonical boundary (`span_offsets_differ`). The generic pieces are
`x86_64_loop_runs.hthr`: `Site::Finishes` (a run from an offset to a goal,
which `Site::Moves` segments compose into), a short JCC whose target is
ahead or behind (`finishes_jcc_short`), a block keeping its flags
(`moves_block_state`), a RET (`finishes_ret`), and
`returns_by_finishing`. `lift_obj_mode1_loop_meets_the_owned_fn` checks it
with `--deny-axioms`; the negative control, GCC's code for the loop
reading `p[i + 1]`, lifts and its encoder check holds, but the proof is
refused (its items are not the ones the proof steps through), so its
contract is never stated.

What D3-loops does not give yet. The proof is written for these bytes:
`c_sum_mode1.hthr` names each item by its position and offset, so another
compiler's layout needs its own proof (or the D4 alignment that finds it),
and the negative control is refused structurally rather than with a
concrete run that differs (a witness needs the machine run on an input,
which no evaluator states as a theorem yet). The Heather side's object is
related to `sum_bytes` through `EndToEnd` as in D3.

**D3-loops, the second loop and the leaf layer (landed 2026-12-06).** The
`sum_bytes` proof restated, for its own bytes, what every System V leaf's
proof needs: the callee-saved registers kept, the frame (memory as entered,
RSP at the return address), the goal at each RET, a JCC one of whose arms
the state rules out (`absurd` by hand), and `finishes_after` with both
offsets and the middle predicate written out. `x86_64_loop_runs.hthr` now
says each once:

- `callee_kept`, `LeafFrame`, `Site::LeafGoal` (an answer in RAX) and
  `Site::leaf_returns`, which turns a body that finishes at its RETs into
  the leaf's `Site::Returns` contract;
- `Site::finishes_leaf_ret`, any RET of a leaf from the frame and its answer;
- `Site::finishes_block` / `Site::finishes_memory`: one item, then what
  finishes where it ends, with no offset restated (the kernel computes it
  from `prog_len(before)`);
- `Site::finishes_jcc_taken` / `Site::finishes_jcc_falls`: a JCC whose
  condition the state decides, only that arm proved;
- the arithmetic GCC's loops keep needing: `word_index_address` (an index
  register's address is the span's offset), `word_counts_differ` (two counts
  below 2^64 compare as numbers), `word_count_nonzero` (TEST of a nonzero
  length), `xor32_self_zero` (`xor eax, eax`).

With it, `crates/cli/tests/fixtures/lift_obj/c_find_mode1.hthr` proves GCC
13's `-O2` code for `size_t first_index(const uint8_t *p, size_t n, uint8_t
c)` (memchr's scan: `while (i < n && p[i] != c) i++`), which GCC rotates and
enters in the middle (`test; jne L2; ret; L1: add rcx, 1; cmp rax, rcx; je
L3; L2: cmp [rdi + rcx], dl; jne L1; mov rax, rcx; L3: ret`): two exits, an
indexed byte compare (`SibPlain`) and a counter compared against the length.
`c_find_returns`: entered with `xs` readable at RDI, its length in RSI and
the byte in DL, it returns `first_index(xs, c)` (`dropin.hthr`'s D0
specification) in RAX, RBX, RBP and R12–R15 kept and memory untouched;
`c_find_refines` restates it as D0's `owned fn memchr8(xs, c, len)`
(`memchr8_span`, from `memchr8_found`/`memchr8_absent`; the length bound
comes from the precondition, so the theorem has no extra hypothesis).
`dropin.hthr` gains `first_index_cons_hit`/`_miss`, the specification one
byte at a time as a compare decides it. The proof is the invariant
(`c_find_head`: RCX the index, RAX/RDI/RDX as entered), one step lemma and
an induction on the remaining bytes; every frame, RET and JCC arm is the
library's. `lift_obj_mode1_second_loop_meets_memchr8` checks it with
`--deny-axioms`; the negative control keeps scanning while the byte *is*
`c` (one byte differs, JE for JNE): it lifts and its encoder check holds,
and the proof is refused at the JNE item it steps (`c_find_step`).

What this does not give yet. The proof still names each item by its
position from the back of the program and the loop's invariant by hand:
another layout of the same C is another (shorter) proof, until D4 infers
invariants; the leaf layer is lemmas, not a tactic that walks the program.
The negative control is refused structurally, not with a concrete run that
differs. `adler32`'s GCC code needs `imul`-free reduction or ADC/SBB and the
64-bit modulo idioms, which are still gray.

**D5, the verification explorer (landed 2026-12-06).** `heather audit-obj
<file.o | dir>... [--json | --tsv] [--proofs <dir>]... [--no-check]`
(`crates/cli/src/audit_obj.rs`) reads every function an ELF object defines
(`STT_FUNC` with a size, in an executable section) and puts each in exactly
one class:

| Class | What the kernel established |
|---|---|
| **Proved drop-in** | A proof module under `--proofs` declares the symbol (`// audit-obj: symbol=… name=… contract=… paths=…`, with an `// audit-obj-claim:` line saying what the contract states), and `heather check --deny-axioms` accepts it over the module `lift-obj` writes for *these* bytes. The report names the theorem and the claim; whether the statement is the one a reader wants is still the reader's to judge. |
| **Lifted (bytes only)** | `assemble(no_fills(), prog, Nil) = bytes` checked by the kernel: the model steps exactly these bytes. No functional contract: the report says so on every row (a one-block leaf's register-effect `Site::Returns` restates the block, not a specification). A declared proof the kernel refused leaves the symbol here, with the refusal. |
| **Gray** | Not lifted: every relocation (a placeholder the linker fills, so the code that runs is not the object's, named by type and target, section symbols by their section), and the decoder's first refusal (an x86 instruction's length is unknown without modelling it, so bytes after it are not examined). |

`--no-check` runs no kernel and calls the decoder's verdict *decoded (not
checked)*, never lifted. The gray census groups blockers by kind and form,
most functions first: `unmodelled-opcode` (mnemonic hint and opcode bytes,
REX dropped), `non-canonical-encoding`, `relocation`, `external-jump` (a
CALL/JMP leaving the symbol, a tail call or a call to a sibling), `indirect-jump`,
`jump-into-instruction`, and the ABI features the model lacks:
`abi-stack-frame` (PUSH/POP/LEAVE, `sub rsp, imm`), `abi-sse`,
`abi-string-op` (reads DF), `abi-concurrency` (LOCK, CMPXCHG/XADD). Every
report ends with the model and trust boundary: what is modelled, what
*lifted* and *proved* mean, what is assumed (the audited bytes are the ones
that run, the caller meets the precondition), and what is outside the model
(System V's 16-byte alignment, the red zone, SSE/x87 state, x86-TSO,
relocations, the C-ABI shim; and that equivalence with a Heather `.o` is the
contract composed with `EndToEnd`, not one stated theorem).

`audit_obj_separates_lifted_from_proved_and_names_the_gray` pins it on a
ten-function GCC 13 `-O2` object (`fixtures/lift_obj/audit.c`): `sum_bytes`
and `first_index` proved (their fixtures carry the header), `mix`,
`max_u64` and a static `helper` lifted bytes-only, and `scale` (SSE),
`call_strlen` (PLT32 relocation, `sub rsp`), `uses_helper` (a CALL out of the
symbol), `keep_regs` (IMUL from memory) and `classify` (a PC32 table read)
gray with those reasons; the buggy search's object in the same directory is
lifted with its proof refused, not proved. The JSON and TSV forms are
pinned to the same verdicts.

**D2c, a census-driven opcode pack (landed 2026-12-06).** The census is
`crates/cli/tests/fixtures/lift_obj/census.c`: 39 leaf routines in the
shape of Linux's `lib/` (string.c's `strlen`…`memscan`, `memweight`, crc32
and crc16 bit loops, `hweight64`, `gcd`, `int_sqrt`, `find_first_bit`,
`bsearch`, `hex_to_bin`, LE accessors) and zlib's `adler32`, written fresh
and compiled as kernel code is, with Ubuntu's GCC 13.3
`-O2 -mno-red-zone -mno-sse -c` (CET's `endbr64` included). None calls
another or libc on purpose, so a gray row is about instructions or the ABI,
not linking (GCC still turns `k_memset`'s loop into a `memset` call, and the
census says so). `census_gcc13.s` is GCC's assembly for it, whose `.text`
and relocations match the object byte for byte, for machines without GCC
13. `heather audit-obj` over the object, before and after:

| | Lifted (encoder `refl` checked by the kernel) | Gray |
|---|---|---|
| Before D2c | 9 (`strlen`, `strnlen`, `memcmp`, `memchr`, `memscan`, `memweight`, `hweight64`, `gcd`, `count_byte`) | 30 |
| After D2c | 18 (+ `strchr`, `strrchr`, `strspn`, `adler32`, `crc32_le_bits`, `jhash_mix`, `fnv1a`, `int_sqrt`, `rol32`) | 21 |

Before D2c the first refusals ranked: an immediate or shift form (`83`,
`c1`, `d1`, `d3`: 7 functions, six of them 32-bit), byte `test`/`cmp`
between registers (`84`, `38`: 5), `imul r32, r/m32, imm32` (1), then
the 66 prefix, word MOVZX, memory operands and LEA32 (2–3 each). The
first two families and the IMUL are what D2c adds, with NEG and NOT (the
bytes right after crc32's shift are `f7 da`), all register-direct, as
x86_64.hthr's leaf-code (foreign) forms in GNU `as`'s encodings:

- `Alu32RI8` / `Alu32RI32`: ADD, OR, AND, SUB, XOR, CMP of a 32-bit register
  with a sign-extended imm8 (`83 /d ib`) or an imm32 (`81 /d id`, EAX
  without REX in the accumulator form `05`/`0d`/…/`3d`);
- `Shift32`: ROL, SHL, SHR, SAR of a 32-bit register by an imm8, by one
  or by CL (`c1`/`d1`/`d3`), the count masked to five bits, flags left
  undefined (an undefined flag is never read: `block_reads`);
- `Unary32`: NOT and NEG (`f7 /2`, `/3`);
- `Byte8RR`: CMP and TEST of two byte registers (`38 /r`, `84 /r`), and
  `CmpR8I`, CMP of a byte register with an imm8 (`80 /7 ib`, `3c` for AL);
- `Imul32RI`: `imul r32, r/m32, imm32` (`69 /r id`), its flags undefined.

Each operand is a `Reg32`: `R32Low` (EAX–EDI, written without a REX, where
a byte operand's codes 4–7 are AH–BH, `Reg32::byte`) or `R32Rex` (any
register under a REX without W, where they are SPL–DIL), so the REX is part
of the instruction and every form still has exactly one encoding.
`canonical_bytes_unique` holds as before (from decoder completeness, which
now covers the seven constructors, each in a declaration of its own), and
`foreign_propose_complete` and `ordinary_form_complete` cover them, all
with no axiom. Two changes to the decoders came with it. `decode_instruction`
now hands bytes a D2c proposal accepts straight to the leaf-code decoder
(`d2c_proposal`): the native decoders before it read such bytes' ModRM or
immediate as their own fields and stall on symbolic bits, and none of them
accepts these bytes (each native form's completeness says so). And the
fetched-step decoder read *any* REX'd `c1 /r ib` as ROR (`RorRI32`, digit
1); it now checks the digit, so `rol r32, imm8` under a REX is not stepped
as a rotate right. (`foreign_step_complete` now asks only that the emitted
forms pass the bytes by, a reduction to `None`, rather than equating two
decoders by `refl`; that kept 256-case proofs inside the kernel's fuel.)
`lift-obj` mirrors the forms (`R32`/`R32Pair`), the every-form GNU `as`
function grows by 26 of them, and the round-trip unit test covers every
register with and without REX. The function-IR inventory counts 46 forms.

What stays gray, honestly, by first refusal (21): memory operands of the
32/64-bit ALU and byte stores without REX (`k_csum_add32`, `k_sum_words`,
`k_get_le32`, `k_strcpy`, `k_memcpy`, `k_memmove`, `k_max_array`,
`k_add_u64`, `k_bsearch_u64`), a byte CMP with a memory operand in the
`3a` direction (`k_strcmp`, `k_strncmp`), the 66 prefix (`k_crc16_bits`,
`k_swab16`, `k_put_le16`), word MOVZX (`k_fletcher32`, `k_csum16`), LEA of
a 32-bit register (`k_hex_to_bin`, `k_parse_u64`), REX.W `83`'s SUB form
(`k_reverse_bytes`; `AddRI8`/`CmpRI8` are the only REX.W `83` forms),
TZCNT (`k_find_first_bit`, which the census used to file under SSE: F3 is
its prefix, not SSE's), and `k_memset`'s call to `memset` (a PLT32
relocation and a stack frame). ADC/SBB, which `k_csum_add32` reaches next,
and 32-bit LEA/CMOV are left out: no proposal is made for them, so they
are refused by offset like any unmodelled byte. `audit_obj_census_of_gcc_leaf_routines`
pins the nine new lifts, six of these refusals and the summary.

**D3-loops, a walk tactic and a third loop (landed 2026-12-06).**
`lib/std/arch/x86_64/x86_64_walk.hthr` is a Heather `Tac`: `walk_block`,
`walk_taken`/`walk_falls`, `walk_ret` and `walk_by` prove a
`site.Finishes(writes, from, pre, goal)` goal item by item. Each reads the
item that starts at the goal's offset off the lifted program's term
(`item_at`, x86_64_loop_runs.hthr, a label's offset computed by `Numeral`),
picks its `Site::walk_*` lemma, and fills in what evaluation decides: the
site, the offset, the item's instructions, operand or condition and target,
the `FillsFit` side by `trivial`, the item found there and a jump's landing
by `refl`. What a proof is about stays its author's: the predicate after a
block, each step's proof, the predicate a JCC reads and why the state
decides it, the frame at a RET. The term it builds is checked at the goal
like any tactic's, so a wrong item, offset or lemma is a refusal at the
`by`, not a hole.

With it `crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr` proves
the census's `k_strlen` (GCC peels the first test and walks a pointer:
`cmp byte [rdi], 0; je; mov rax, rdi; L: add rax, 1; cmp byte [rax], 0;
jne L; sub rax, rdi; ret; xor eax, eax; ret`): `c_strlen_returns`, entered
with a NUL-terminated `xs` readable at RDI, returns `first_index(xs, 0)` in
RAX, the callee-saved registers kept and memory untouched, and
`c_strlen_refines` restates it as D0's `owned fn memchr8(xs, 0, len)`:
strlen is memchr's verified core at the byte zero. No step names an item's
position, offset or instructions (c_find_mode1.hthr names them all); the
proof is the invariant RAX = RDI + i, one step lemma (`c_strlen_step`) and
an induction on the bytes after RAX (`c_strlen_loop`). It checks with
`--deny-axioms`, and `audit-obj --proofs` reports `k_strlen` in the census
as **Proved drop-in** (`c_strlen_refines`). The negative control, GCC's code
for a loop that stops at a newline (`cmp byte [rax], 10`), lifts and its
encoder check holds; the proof is refused at `c_strlen_step` (the CMP's
immediate is 10, not the 0 the predicate reads), and `audit-obj` keeps it
at Lifted with the refusal (`lift_obj_mode1_third_loop_strlen_by_the_walk_tactic`).

What this does not give yet. The walk reads items and fills offsets; it
does not find invariants (still the author's, per layout, until D4), and it
proves `Finishes` goals only, not a whole `Returns` contract on its own. A
step whose predicate needs a JCC's arm ruled out still writes why. And the
negative control is still refused structurally, not by a concrete run that
differs.

---

## 7. Open Design Questions & Hard Boundaries

1. **System V ABI details foreign code uses that Heather doesn't:**
   16-byte stack alignment at `call`, the 128-byte red zone below `RSP`
   (disabled in Linux kernel `-mno-red-zone`, present in userspace libc!),
   `DF=0`, and XMM/SSE caller-saved clobbers (see
   `docs/surveys/foreign-binaries-survey.md` §6.2). Kernel `.o`s compiled with
   `-mno-red-zone -mno-sse` are actually *easier* first targets than glibc!
2. **Intrusive cyclic kernel structures (`list_head`, `rbtree` with parent pointers):**
   Leaf buffer/word functions work directly with `owned fn`'s disjoint spans.
   Cyclic pointer graphs will need `issues/separation-algebra-ownership.md` or
   index/arena encodings.
3. **Concurrency (x86-TSO, `lock cmpxchg`, RCU):**
   Explicitly out of scope for Stages D0–D5; focus first on single-threaded /
   lock-held leaf subsystems (`lib/`, `crypto/`, parsers, checksums, sorting,
   metadata decoders), where hundreds of security-critical C functions live.
4. **C-to-Heather source translation helper (optional, untrusted):**
   Once D0–D3 work, a lightweight Clang-AST → idiomatic `owned fn` translator
   (inferring `&mut` vs read-only slices and bounds candidates) can feed Stage
   D0/D3 automatically — staying completely untrusted because the kernel checks
   both `EndToEnd` and `Refines`.

---

## 8. Key Literature

- **Myreen, Gordon, Slind** — *Decompilation into Logic* (FMCAD 2008 / JFP 2012):
  proof-producing translation of raw machine bytes into functional definitions
  in a theorem prover.
- **Sewell, Myreen, Klein** — *Translation Validation for a Verified OS Kernel*
  (seL4, PLDI 2013): graph-based cutpoint refinement between GCC binaries and
  high-level kernel specs.
- **Sharma, Schkufza, Churchill, Aiken** — *Data-Driven Equivalence Checking
  (DDEC)* (OOPSLA 2013): inferring x86 loop simulation relations from concrete
  executions and verifying them soundly with SMT.
- **Churchill, Padon, Sharma, Aiken** — *Semantic Program Alignment for
  Equivalence Checking* (PLDI 2019): trace-driven product-program alignment
  (automatically verifying glibc SIMD `strlen` against naive `strlen`).
- **Galois SAW / Macaw** & **AWS `s2n-bignum`** (Harrison, HOL Light):
  spec-in-the-middle equivalence between optimized x86-64 binaries and clean
  mathematical specifications.
