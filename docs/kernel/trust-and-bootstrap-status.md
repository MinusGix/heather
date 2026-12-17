# Heather Trust, Bootstrap, and Roadmap Status

**Snapshot date** 2026-12-15, corrected 2026-12-17 after the [trust audit](trust-audit-2026-12.md).
**Claims are stated in [`trust-claims.md`](trust-claims.md)**, each with its theorem, hypotheses, checker, commit and command. This page is the inventory and the roadmap; where the two differ, that page is right. In the older entries below, "unconditional" means "takes no `K0AlgMeta` argument", not "has no hypotheses", and "0 axioms" means no Heather axioms and, for Lean, none beyond `propext`, `Classical.choice` and `Quot.sound`.
**Companion docs:** [`core-kernel-bootstrap-design.md`](core-kernel-bootstrap-design.md) (detailed design log), [`type-theory-ledger.md`](type-theory-ledger.md) (kernel rules), [`../research-tree-map.md`](../research-tree-map.md) (cross-repo capabilities), [`../native/architecture.md`](../native/architecture.md) (native compiler), [`../tactics/architecture.md`](../tactics/architecture.md) (tactics).

This document takes a candid, end-to-end inventory of **what we actually have today in each area**, **every remaining gap in the Trusted Computing Base (TCB)**, and **the concrete work required to close those gaps and reach Heather's end goals**.

---

## 1. Executive Summary: Where Trust Stands Today

Heather now has **two distinct verification worlds** that have not yet been fully stitched together:

1. **The Production Heather Stack (`Ψ` + `bytes_level` + `tactic/` + `lift-obj`)**
   - Full 4-layer DeLaM kernel (`crates/kernel/src/`, about **59k lines** of Rust) with modal code recursion, `Wf`/`IWf`/`M` inductives and codata, `sEq`/`Squash`, and heavy operational accelerations.
   - Optimizing verified native pipeline (`owned fn` → `placement` → `bytes_level` + proved plan-replayer → x86-64/ELF/SysV `.s`), dynamic arena allocation (`Fresh` + `EndToEndArena`), verified data structures (`SparseSet`, `SwissTable`), drop-in `.o` equivalence (`lift-obj`, `audit-obj`, `x86_64_walk`), and reflected tactics (`bv_decide`, `blackboard`).
   - **Trust status:** Zero-axiom inside Heather's own 59k-line Rust kernel `Ψ`; the **full optimizing `owned fn` native compiler stack** — the `bytes_level` backend (`bytes_level_{whole,arena,replay,start}`, **6,507/6,507**, 13.2s Lean), the complete `owned_optimized` frontend + borrow checker + placement + optimizer + arena + x86-64 stack (`owned_end_to_end_replayed`, `owned_end_to_end_arena`, and staged replay combinators, **14,808/14,808**, **31.4s** Rust `--parallel --jobs 4`, **1m25.5s** Lean `--jobs 4`, max subst `19.9M`, warm `export k0 --cache` **47.0s** via `export_proofs`-preserving `DeclRecordCache`), AND **six concrete compiled machine-code certificates** (`scripts/k0-owned-concrete-verify`: System V drop-in `dropin::memchr8` **15,250/15,250**; live static ELF64 `kernels::ident_end` **15,397/15,397**; allocating `Fresh`/arena live static ELF64 `fresh::echo_fresh` **15,237/15,237**; 3-routine in-place sort `nested::sort_u64` **15,552/15,552**; 64-bit SWAR hash-tag kernel `swar_table::key_tag` **15,983/15,983**; and stack-array IEEE CRC-32 drop-in `crc::crc32` **16,917/16,917**, live C-linked `crc32("123456789") = 0xcbf43926`) — is now **independently verified** by both Rust `k0_check` and Lean 4 `k0_lean` `FastCheck` (`--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections). 64-bit `bv_omega` specs, `lift-obj` drop-in equivalence certs, and modal/codata modules (`ForeverN`) remain next.

2. **The Minimal Bootstrap & Independent-Trust Stack (`K0` + Lean 4 + `C0`/`c0_high` + `K0.5`)**
   - **Independent tiny checker `K0`** (`crates/core-kernel`, about **5.5k lines**, `#![forbid(unsafe_code)]`, zero runtime deps, not itself verified) and a **Lean 4 twin `k0_lean`** (`crates/core-kernel/lean`, about **5.3k lines** on the default `FastCheck` path and **73k lines** of proof, no `sorry`, no Mathlib, no axioms beyond Lean's standard three) whose checking function is proved sound (`checkEnvFast_sound`) and, for levels up to 3 with no axioms admitted, consistent (`checkEnvFast_le3_consistent`, Aczel `ZFSet.{4}` model). The file reader, `Main` and the `--parallel` worker pool are outside those theorems.
   - **Verified bootstrap compiler `C0` → `c0_ir` → `c0_func` → `c0_high`** (`lib/c0/`, **10.7k LOC**), now supporting **0..4-arg callees**, **`locals <= 2^20`** (32-bit `disp32` stack slots), and **byte loads/stores** (`CLoadByte`/`CStoreByte`, `HLoad8`/`HStore8`), whose compiler soundness proofs (`compile_prog_sound`, `compile_cmd_sound`, `compile_fcmd_sound`, `compile_c0_fn_returns`, `compile_sysv_fn_returns`, `compile_hexpr_sound`, `compile_hcmd_sound`, `compile_hfn_callee`, `compile_hsysv_returns`, `demo_ergo_returns`) are **strictly verified by both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`2,081/2,081`, `diff = 0`, zero axioms)**.
   - **Standalone K0.5 ELF and its machine-code contracts**
     - **198,628 B** zero-libc static Linux ELF64 checker (**2 GiB** demand-paged BSS, 128 MiB stdin, 20M arena/visited, 200M fuel, verified batched-beta + `subst_lift` memo + WHNF cache + `infer` cache, emitted in-process by `heather export-k0 --emit-k0-5`) with `k0_5_parse` wired directly into `_start` — natively parses and checks human-readable `.k0` text certificates on stdin with **zero Rust `.k0b` encoder in the TCB**.
     - **Verified `.k0` text parser (`k0_5_parse.hthr` + `k0_5_parse_helpers_sound.hthr` + `k0_5_parse_sound.hthr`):** `k0_5_parse_machine_sound` strictly verified in `k0_5_sweep` under `K0 --max-level 3` (0 axioms).
     - The [algorithmic soundness theorems](../../lib/c0/k0_alg.hthr) (`k0_alg_check_env_sound`, `k0_alg_check_env_le3_sound`) are now **100% unconditional** (**0 remaining `K0AlgMeta` obligations**, down from 71 → 0 via constructive Token-Set `D_∞`, 0 `Classical`, 0 `funext`, 0 axioms). Rust and Lean independently verified all **4,204/4,204** declarations in 13.1s (`diff = 0`).
     - [Machine-code proofs](../../lib/c0/k0_5_elf_sound.hthr#L1221) and [start-driver proofs](../../lib/c0/k0_5_start_sound.hthr) prove, under the hypotheses listed in [trust-claims §6](trust-claims.md), the Linux `_start` strict `.k0` text path (`SYS_read` loop → `"k0 1"` → `parse` → `arena` → mode 4 → `check_env` → `SYS_write` → `SYS_exit(0)` → `K0StrictEnvWF` / `K0StrictEnvWFLe3`) directly on `k0_5_elf_prog()`.
   - **Trust boundary.** The Lean checking function has a soundness theorem with no hypotheses and a consistency theorem for levels up to 3 (`checkEnvFast_sound`, `checkEnvFast_le3_consistent`). The K0.5 executable has a machine-code theorem (`k0_5_start_strict_sound`, `k0_5_start_strict_sound_le3`), accepted by both `k0_check` and `k0_lean`, that is **not yet usable as a trust root**: it assumes memory and Linux law records that no model has been shown to satisfy, its input-domain hypothesis `hdom` is false for every certificate that declares something, and the executable exits 0 on some inputs the theorem does not cover. Its emitted bytes are now tied to the program the theorem is about. See [trust-claims §5 and §6](trust-claims.md) and the issues linked there.

### Independent replay of K0.5

**Unified 9-root unconditional snapshot from 2026-12-15 (verified cached, batched-beta, 2 GiB BSS K0.5 ELF + `K0AlgMeta` 71 → 0 + end-to-end `_start` Linux syscall trace + `k0_lean` arena-backed `FastCheck`).**
Rust `k0_check` and pure kernel-verified Lean 4 `k0_lean` (`FastCheck`) independently verified **9,466 of 9,466** declarations across all nine roots in [scripts/k0-5-verify](../../scripts/k0-5-verify) in strict mode with `--max-level 3`, zero axioms, zero skips, zero rejections, and `diff = 0` (`95,370,219` bytes, SHA-256 `177c4beb5792148ad4c244c823c039ba3f38f74c219203a45aa73ccaf8737b1a`; Rust `--parallel --jobs 4` `104.8s`, Lean `FastCheck` `--parallel --jobs 2` `430.0s`).


Run [`scripts/k0-5-verify`](../../scripts/k0-5-verify) with the Rust toolchain
and the repository’s pinned Lean toolchain. It builds the exporter and both
checkers, exports the shared certificate and compares their reports. Even
a skip caused solely by a dependency fails the run. With arena-backed
`FastCheck` (`--parallel --jobs 2`, `ulimit -v 16G`), the full 9,466-declaration
Lean replay takes ~7m10s on this machine (Rust `--parallel --jobs 4`: ~1m45s).

Rust meters substitution visits separately from reduction steps. The 9-root
K0.5 replay uses 10 million steps and 128 million substitution visits per
declaration (peak observed: `56,132,882` in `hstep_whnf_w_elimw`, down from
`115,681,400` after splitting deep `let` chains). The default
cap for other Rust runs (including `scripts/k0-owned-optimized-verify`, peak
`19.9M`) is 32 million.

`k0_lean` defaults to `FastCheck` with [bounded parallel replay](../../crates/core-kernel/lean/CoreKernel/FastParallel.lean)
(`checkEnvFast_of_all_verified` proves parallel acceptance implies serial
`checkEnvFast` acceptance, which composes with `checkEnvFast_sound` and
`checkEnvFast_le3_consistent`); `--legacy` retains tree-walking `Check.lean`
and `checkEnvParallel_eq`.

Read the [ELF proofs](../../lib/c0/k0_5_elf_sound.hthr) as separate claims.

| Root | What a successful replay establishes |
|---|---|
| `k0_5_elf_binary_complete` | The program fits, the checker callee has its specified behavior with the concrete BSS layout, and the exit block sets up a Linux exit request. |
| `k0_5_elf_sound`, `k0_5_elf_sound_le3` | No `K0AlgMeta` argument: given layout, initial state, stack space and strict mode, a successful summary yields `K0AlgCheckEnv` AND `K0StrictEnvWF` (or `K0StrictEnvWFLe3` under `K0DeclsLevelsLe3`). |
| `k0_5_start_strict_sound`, `k0_5_start_strict_sound_le3` | End-to-end Linux `_start` syscall-trace soundness, under the hypotheses of [trust-claims §6](trust-claims.md), on `k0_5_elf_prog()`: `stdin` (`SYS_read` loop → `"k0 1"` → `parse` → `arena` → mode 4 → `check_env` → `SYS_write(40B)` → `SYS_exit(0)`) implies `K0StrictEnvWF` / `K0StrictEnvWFLe3`. |
| `k0_5_parse_machine_sound`, `k0_5_arena_machine_sound` | The parser and arena routines satisfy their individual machine-code contracts. |
| `mem_arena_match_to_raw`, `mem_decls_match_to_decls_in` | The memory representations used at stage boundaries agree under the stated hypotheses. |

`k0_5_start_strict_sound` and `k0_5_start_strict_sound_le3` compose the full
Linux `_start` read loop, parser, arena validation, mode-4 checker, output
write, and exit into single end-to-end theorems over `stdin` (`LinuxRun`),
under an `hdom` input-domain hypothesis that, as stated, no certificate with a declaration satisfies ([issue](../../issues/k0-5-start-theorem-vacuous-hdom.md)), and memory and Linux law records with no witness ([issue](../../issues/k0-5-law-records-uninstantiated.md)).
Running the emitted ELF on its own certificate is a separate native self-check
([`issues/k0-5-whnf-conv-cache-and-fuel.md`](../../issues/k0-5-whnf-conv-cache-and-fuel.md)).
The Lean axiom audit of `checkEnvFast_sound`, `checkEnvFast_le3_consistent`,
and `checkEnvFast_of_all_verified` on 2026-12-14 listed `propext`,
`Classical.choice`, and `Quot.sound` only. Zero Heather axioms means that every
exported declaration has a checked body. Theorems may still have explicit
premises.

### Trust-Level Snapshot Across Areas

| Area | Location | Size (LOC) | What Is Proved Today | Verified By | Biggest Missing Piece for Full Trust |
|---|---|---|---|---|---|
| **`K0` Rust Checker** | `crates/core-kernel/src/` | 5.5k | Exact Rust↔Lean empirical parity (`diff = 0`) + unit/negative tests | Human audit + `k0-crosscheck` | Not itself formally verified (optional once `k0_lean` or verified `K0.5` checks the cert) |
| **`K0` Lean Checker & Metatheory** | `crates/core-kernel/lean/` | 5.3k checker (default path) + 73k proofs | Unconditional `checkEnv_sound` → `Declarative`; unconditional `checkEnv_le3_consistent` / `checkEnv_le3_no_empty` / `checkEnv_le3_no_sEmpty` (`--max-level 3`, `ZFSet.{4}`); `NatLit`/`sEq` conservativity | **Lean 4 kernel** (0 `sorry`, 0 custom axioms, 0 Mathlib) | The file reader (`WireLex.lean`, `FastWire.lean`), `Main` and the `--parallel` pool are unproved |
| **`Ψ → K0` Exporter** | `crates/cli/src/export_k0.rs` | 1.9k | Untrusted producer for soundness; emits `.k0` / `.k0b` / `k0_5` ELF | Tested on `std`, `kernel_model`, `c0/*`, `k0_5/*` | Refuses `IWf`, `M`/codata, `ULam`/`UApp`, modal DeLaM; `.k0` text bypasses the legacy encoder |
| **`C0` Bootstrap Compiler Stack** | `lib/c0/c0*.hthr` | 10.7k | End-to-end `Site::Returns` for `c0`, `c0_ir` (+`CLoadByte`/`CStoreByte`), `c0_func` (`locals <= 2^20`), `c0_high` (`HLoad8`/`HStore8`, `0..4`-arg `compile_hfn_callee`/`compile_hsysv_returns`, `demo_ergo_returns`) | **`K0` + Lean 4 `k0_lean --max-level 3` (`2,081/2,081`, `diff = 0`, 0 axioms)** | Recursive callee-to-callee calls (fuel-indexed) if needed for recursive `K0.5` helpers |
| **K0.5 ELF** | `lib/c0/k0_*.hthr` | 198 KB ELF (2 GiB BSS) | Parser, arena, cached checker, exit & full Linux `_start` trace (9,466/9,466 Rust+Lean `diff = 0`) | [Replay scope](#independent-replay-of-k05) | Hypotheses with no witness, a vacuous `hdom`, and inputs that exit 0 unchecked ([trust-claims §6](trust-claims.md)); the native self-check stops at 8,912 of 9,466 |
| **Full Heather Kernel `Ψ`** | `crates/kernel/src/` | 59k | `lib/kernel_model/` models slices of semantics; runtime self-checks | Human audit + Rust tests | No machine-checked soundness proof for the 59k-line Rust implementation or full DeLaM metatheory |
| **x86-64 & Linux Model** | `lib/std/arch/x86_64/`, `lib/std/os/linux/` | 21.2k+ | 120+ x86-64 encodings tested vs GNU `as` + live CPU; `Site::Returns`/`Finishes`; ELF64 header | Heather `Ψ` (subset in `K0` + Lean 4) | Physical ISA/kernel boundary (inherent TCB), plus remaining GCC ISA forms (mem-ALU, `ADC`/`SBB`, SIMD) |
| **Optimizing Native Stack (`bytes_level` + `owned_optimized` + Concrete Certs)** | `lib/native/bytes_level/`, `lib/lang/ownership/` | ~148k+ (with `lib/native/`) | Zero-axiom `EndToEnd`, `EndToEndArena`, `replay_with_sound`, `lower_started_runs`, `lower_started_arena_runs`, `owned_end_to_end_{replayed,arena}`, concrete compiled `memchr8`, `sort_u64`, `key_tag` & `crc32` (`.s`) + `ident_end` & `echo_fresh` (ELF64), `SparseSet`/`SwissTable`, `lift-obj`/`audit-obj` | **`bytes_level` (13 roots): `6,507/6,507` (13.2s Lean); `owned_optimized` (7 roots): `14,808/14,808` (31.4s Rust / 1m25.5s Lean); 6 concrete compiled certs (`scripts/k0-owned-concrete-verify`): `dropin::memchr8` `15,250/15,250`, live ELF64 `kernels::ident_end` `15,397/15,397`, allocating arena ELF64 `fresh::echo_fresh` `15,237/15,237`, 3-routine `nested::sort_u64` `15,552/15,552`, 64-bit SWAR `swar_table::key_tag` `15,983/15,983`, and stack-array IEEE `crc::crc32` `16,917/16,917` — BOTH Rust `K0` + Lean 4 `k0_lean --max-level 3` (`diff = 0`, 0 axioms)** | 64-bit `bv_omega` specs (`dropin::memchr8_span`), `lift-obj` drop-in equivalence certs, and `M` codata (`ForeverN`) |
| **Tactics & Reflection** | `lib/std/tactic/`, `crates/elab/src/` | ~28k+ Heather | Untrusted by design (all proof terms checked by kernel); reflected `bool_taut`, `bv_decide`, `blackboard` | Kernel-checked outputs | Proof-term size / fuel scaling under `K0` (tactics that emit huge terms can exceed `K0` fuel) |

---

## 2. Detailed Inventory: What We Have in Each Area

### 2.1 `K0` Minimal Core Kernel (Rust + Lean 4)

- **Theory:** 40-constructor, layer-free Martin-Löf Type Theory with explicit predicative `Sort(u64)` (non-cumulative), `Pi`/`Lam`/`App` (η), `Sigma`/`Pair`/`Fst`/`Snd` (η), `Unit`/`Triv` (η), `Empty`/`ElimEmpty`, `Sum`/`Inl`/`Inr`/`Case`, `Nat`/`Zero`/`Succ`/`NatLit`/`ElimNat`, `Id`/`Refl`/`J` (no UIP/K), `W`/`Sup`/`ElimW`, `Wf`/`Supf`/`ElimWf` (derived `Vec`/`Fin`/`nth`), `SEq`/`SRefl`/`SEmpty`/`ElimSEmpty` (strict proof-irrelevant equality without `transp`), and `Squash`/`MkSquash`/`ElimSquash`/`UnsquashEmpty`.
- **Rust checker (`crates/core-kernel/src/`, about 5.5k lines):**
  - `#![forbid(unsafe_code)]`, **zero runtime dependencies**.
  - Hash-consed text wire format (`.k0`) and flat binary wire format (`.k0b` via `wire::encode_bin`: 40 B header + `64 B/node` arena + `24 B/decl` table).
  - Depth limits (`MAX_WIRE_DEPTH = 2048` in Rust and Lean; K0.5 allows 4096), metered substitution (`subst_b`, preventing DAG blowup), `u64::MAX` universe-overflow guards, and sound fuel-skipping + poison propagation (skipped declarations never enter `Env`; downstream dependents become `SkippedDependsOn`).
  - CLI binary `k0_check` is strict by default (exit status 0 when every declaration verified, 1 when one was refused or skipped, 2 for a malformed or empty certificate; `--lenient` relaxes the first) and supports `--verdicts`, `--fuel`, `--subst-limit`, `--max-level`, `--parallel`, `--jobs N` (bounded speculative `std::thread::scope` pool with per-worker `Rc` materialization and $O(1)$ `Env` prefix limit), `--progress`, `--print-verified`, `--print-slow N`, `--print-roots N` (human-readable root statement audit), and `--emit-bin <file.k0b>`.
- **Lean 4 twin & metatheory (`crates/core-kernel/lean/`, about 81k lines in all, no `sorry`, no Mathlib, no axioms beyond Lean's standard three, toolchain pinned by `lean-toolchain`, axioms guarded by `Spec/AxiomGuard.lean`):**
  - Executable checker (`Check.lean`, `Reduce.lean`, `Subst.lean`, `Wire.lean`, `Expr.lean`, `Ctx.lean`, `Fuel.lean`, `Main.lean`: ~1,669 LOC) compiled to `k0_lean`.
  - Declarative specification & metatheory (`CoreKernel/Spec/`, ~43,972 LOC):
    - `Declarative.lean`: human-auditable inductive typing (`HasType`) and conversion (`DefEq`, `DefEqTy`) rules.
    - `Confluence.lean`, `Reduction.lean`, `DeBruijn.lean`: Church–Rosser confluence and de Bruijn algebra.
    - `DomainModel.lean` + `Fundamental.lean` + `Inversion.lean` + `Metatheory.lean`: Scott `D_∞` domain model proving injectivity of type constructors, subject reduction, and typing inversion without normalization.
    - `NatLitConservativity.lean` & `SEqConservativity.lean`: syntactic desugaring / conservativity proofs (`NatLit` desugars to unary `Zero`/`Succ`; `sEq` is conservative).
    - `Soundness.lean`: **unconditional end-to-end soundness** (`checkEnv_sound`, `checkEnv_wellTyped`, `checkDecl_desugar_sound`) — no custom axioms.
    - `Consistency.lean`: self-contained Aczel `ZFSet.{4}` set-theoretic model with 4 cumulative universes `U0 ∈ U1 ∈ U2 ∈ U3` proving `empty_uninhabited`, `sEmpty_uninhabited`, `nat_zero_ne_succ`, and `sort_levels_distinct` (`l ≤ 2`, enclosed in `sort 3`) for the bounded-universe fragment `HasTypeLe`/`DefEqLe`.
    - `CheckConsistency.lean`: **unconditional end-to-end executable-checker consistency** (`checkEnv_le3_consistent`, `checkEnv_le3_no_empty`, `checkEnv_le3_no_sEmpty`, `checkEnv_le3_no_closed_empty_term`) proving directly via a Tarski-universe `ZFSet.{4}` semantic typing model that no environment accepted by `checkEnv` under `--max-level 3` (with `allowAxioms = false`) can inhabit `Empty l` or `SEmpty l` — ZERO `sorry`, ZERO custom axioms (only Lean's standard `[propext, Classical.choice, Quot.sound]`).
- **Automated comparison:** `scripts/k0-crosscheck` runs both checkers on a certificate and requires each to verify every declaration and to list the same ones. `scripts/k0-conformance` holds both to a corpus of accepted, rejected and malformed files (`crates/core-kernel/tests/conformance/`) and to several thousand one-token mutations of exported theorems, verdict by verdict; its Rust half runs in every `scripts/test` lane, and `crates/cli/tests/k0_5_elf.rs` runs the K0.5 executable on the same corpus.

### 2.2 `Ψ → K0` Export & Zero-Python Tooling (`crates/cli/src/export_k0.rs`)

- Translates elaborated Heather `Ψ` declarations in the layer-free fragment to `K0`, with strict cone pruning (`--root`), optional inline `K0` verification (`--check`, `--strict`), direct `.k0b` binary output (`--bin`), and **in-process zero-Python ELF64 emission (`--emit-k0-5 <elf>`)** via `function_ir_source::with_reads`.
- **Exact refusal boundary in `translate_psi`:** refuses `Supi`/`ElimIWf` (indexed `IWf`), `Corec`/`Out` (codata `M`), `ULam`/`UApp` (universe polymorphism), modal terms (`CtxLam`/`CtxApp`/`TyLam`/`TyApp`/`BoxTy`/`BoxTm`/`LetBox*`/`ElimCode*`), unspelled checked intros (`PairAt`/`InlAt`/`InrAt`), context/type global bindings, and globals over non-`Nil` context variables.
- **Verified corpus on `master`:** `std` (`nat`, `bool`, `option`, `list`, `bitvec`, `utf8`, `semiring`, `world`), `kernel_model`, and the entire `lib/c0/` + `lib/c0/k0_5_*` stack (`core_tests`, `library_sweep`, `c0_sweep`, `k0_5_sweep`).

### 2.3 `C0` Verified Bootstrap Compiler Stack (`lib/c0/c0*.hthr`)

Built in clean, strictly `K0` + Lean 4 verified layers:

1. **Rung 1 (`c0.hthr`, `c0_asm.hthr`, `c0_mem.hthr`, `c0_call.hthr`, `k0_5_dag.hthr`):** Straight-line ALU/Cmov, short branches/loops, flat 64-bit loads/stores, near `CALL`/`RET` subroutines, and O(1) concrete byte certification (`sample_*_bytes_eq`, `k05_dag_acyclic_bytes_eq`).
2. **Rung 2 structured `Cmd` IR (`c0_ir.hthr`):** 10-construct recursive `Cmd` IR, O(1) algebraic 32-bit near jumps up to $2^{31}$ B (`near_forward_any`/`near_back_any`), monotonic automatic label allocation, interval-disjointness algebra (`Outside`/`Inside`), and unified `compile_cmd_sound`.
3. **Rung 2b `FCmd` + ABI (`c0_func.hthr`):** Stack-frame locals (`FSpill`/`FReload` via 5 B `[rsp + 8*k]`), structured `FCall` with depth-threaded `C0Callee.spec(d_call, ...)`, 27 B internal C0 ABI (`compile_c0_fn`, `compile_c0_fn_returns`, `compile_c0_fn_callee`), arbitrary-prefix System V AMD64 ABI (`compile_sysv_fn`, `compile_sysv_fn_returns`), and O(N) compositional `prog_len` proofs.
4. **Track A Higher-Level `c0_high` IR (`c0_high.hthr`, 2,566 LOC):**
   - Eliminates manual `S0..S7` register allocation and register-clobber bugs by construction.
   - Virtual local variables `0..locals-1` abstracted by `HFrameRel` + `StackAboveEq(stack, d + 8 * locals, m, m2)`.
   - Pure expressions `HExpr` (`HConst`, `HVar`, `HBin`, `HShiftImm`, `HSelectEq`, `HSelectLt`, `HLoad`, `HIndexLoad`) compiled with an automatic register-stack discipline proved non-clobbering by `compile_hexpr_sound`.
   - Structured commands `HCmd` (`HNop`, `HSet`, `HStore`, `HSeq`, `HIfNz`, `HWhileNz`, `HCall1/2/3`) proved sound via cumulative-fuel induction (`compile_hcmd_sound`).
   - End-to-end `Site::Returns` wrappers (`compile_hfn2_callee`, `compile_hsysv2_returns`) that automatically discharge `R12..R15` and `ret_addr` preservation with zero register/slot boilerplate in `HSysV2Pre`.
   - Live-executed multi-function SysV AMD64 demo (`demo_hash_array` 310 B calling `demo_mix_step` 96 B via genuine `FCall(10)` + `demo_mix_is_callee`, zero `no_callees` cheat): **1,784/1,784 Rust↔Lean `diff = 0`**, **7/7 live x86-64 `ctypes` tests passing**.

### 2.4 `K0.5` Standalone Native ELF64 Checker (`lib/c0/k0_5_*.hthr`)

The [standalone checker](../../lib/c0/k0_5_elf.hthr) is a **198,628-byte** static
Linux x86-64 executable (SHA-256 `d6fe7c20ea7a89c6bdc9b3253913be38c11989bfc43cb75eb7dd374e4b19573b`).
It reads `.k0` text from stdin into a **128 MiB** buffer, uses a **2 GiB**
demand-paged BSS region (`20,000,000` arena & visited slots, `1,400,000` work
words, `15,360` local-context/cache words, `200,000,000` per-decl fuel), runs
a verified batched-beta + `subst_lift` memo + WHNF cache + `infer` cache
checker, and writes five 64-bit counters (`[verified, axioms, fuel_skips, dep_skips, rejected]`).
A successful check requires the last four counters to be zero, with the verified
count matching the input. The [stage contracts](#independent-replay-of-k05)
and `k0_5_start_strict_sound` prove this Linux `_start` path sound under the hypotheses in
[trust-claims §6](trust-claims.md) (9,466/9,466 accepted by Rust and Lean, `diff = 0`).

Native execution benchmarks on the emitted 198,628 B binary (2026-12-15):
- Three-declaration ill-typed negative control: `exit = 20`, `[1, 0, 0, 1, 1]` (rejects the ill-typed body, skips its dependent, accepts the independent declaration).
- Focused `k0_alg::k0_alg_check_sound` (`847` decls, `6.93 MB`): **`exit = 0`, `847 / 847` verified** (`0` skips, `0` rejections) in `28.43s`.
- Full `k0_alg::k0_alg_check_env_sound` (`4,204` decls, `27.69 MB`): `exit = 21`, **`4,056 / 4,204` verified** (`1` skip, `147` dep-skips, `0` rejections) in `86.95s` (down from 25 skips on the uncached 178 KB baseline).
- `k0_5_elf_sound::k0_5_elf_binary_complete` (`4,535` decls, `55.63 MB`): `exit = 21`, `4,237 / 4,535` verified (`21` skips, `277` dep-skips, `0` rejections) in `269.09s`.
- Full 9-root self-check certificate (`9,466` decls, `95.37 MB`): `exit = 21`, **`8,912 / 9,466` verified (`94.1%`)** (`50` skips, `504` dep-skips, `0` rejections) in `582.87s` (the baseline 178 KB ELF could not parse >64 MiB and crashed with `SIGSEGV` once `arena_len` exceeded `visited_cap`). Per-declaration arena reclamation remains tracked in [`issues/k0-5-whnf-conv-cache-and-fuel.md`](../../issues/k0-5-whnf-conv-cache-and-fuel.md).

### 2.5 Main Heather Ecosystem (`Ψ`, `bytes_level`, `lift-obj`, Tactics, Data Structures)

- **`owned fn` → `bytes_level` → x86-64/ELF/SysV `.s`:** Zero-axiom `EndToEnd` & `EndToEndArena` (`Fresh` 5/5 stages), proved plan-replayer optimizer (`bytes_level_replay`/`search`, branch facts, pruning, CSE, short jumps, coalescing), stack arrays (`List::on_stack`), hardware `TZCNT`/`LZCNT`/`POPCNT`, verified `SparseSet` and 64-bit SWAR `SwissTable`.
- **Drop-in `.o` Replacement:** `heather lift-obj`, `heather audit-obj` (honest Proved / Lifted / Gray trust census), 120+ x86-64 instruction forms, `x86_64_loop_runs`, `x86_64_walk` (GCC `strlen` proved drop-in against `memchr8` without naming offsets), `crc32` drop-in `.o`.
- **Tactics:** ~28k LOC in `lib/std/tactic/` (`blackboard` + 10 micro-solvers, `cs_grind`, `induct_grind`, `omega`, `bv_decide`, `Snapshot`, `reflect_kit`, `bool_taut`).

---

## 3. Complete Trust-Boundary & TCB Gap Audit

Every remaining gap between "what we have today" and "maximum realistic mathematical & bare-metal trust" falls into one of three tiers.

### Tier A — True Formal Proof Gaps (Closable by Proof Engineering)

1. **Gap A1. Functional soundness of K0.5 machine code**
   - The following stage proofs are available.
     - Layer-free Heather formalization of `CoreKernel/Spec/Declarative.lean` (`lib/c0/k0_spec.hthr`) with explicit primitive level bounds and algorithmic-to-declarative soundness under `K0AlgMeta` (`lib/c0/k0_alg.hthr`: `k0_alg_check_env_sound`, `k0_alg_check_env_le3_sound`, strictly verified by **both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`881/881`, `diff = 0`, 0 axioms)**).
     - All four checker modules (`k0_5_arena`, `k0_5_core`, `k0_5_conv`, `k0_5_check`) ported cleanly into `c0_high` and proved machine-code sound via `c0_high_hoare.hthr` against `k0_alg` (`k0_5_arena_machine_sound`, `k0_5_core_sound`, `k0_5_conv_sound`, `k0_5_check_helpers_sound`, `k0_5_check_hi_sound`, `k0_5_check_sound`, `k0_5_check_env_sound`).
     - The [ELF package](../../lib/c0/k0_5_elf_sound.hthr) specializes the checker callee to the assembled program. Separate lemmas cover the code and BSS layout, memory representations and exit block.
   - See [independent replay](#independent-replay-of-k05) for the explicit hypotheses and remaining driver obligations.
   - *Reopened by the 2026-12 audit.* The composed start theorem is not yet applicable: [`hdom` is vacuous](../../issues/k0-5-start-theorem-vacuous-hdom.md), [the law records have no witness](../../issues/k0-5-law-records-uninstantiated.md), and [the executable accepts inputs the theorem excludes](../../issues/k0-5-input-validation.md). Closed by the same audit: [the emitted bytes are tied to the proved program](../../issues/k0-5-elf-bytes-unbound.md).

2. **Gap A2 (CLOSED on `master`): Binary `.k0b` Encoder Removed from `./k0_5` TCB**
   - *Closed (`lib/c0/k0_5_parse.hthr`, `lib/c0/k0_5_parse_helpers_sound.hthr`, `lib/c0/k0_5_parse_sound.hthr`, `lib/c0/k0_5_elf.hthr`):*
     - Wired the K0-verified native x86-64 `.k0` text parser `k0_5_parse` directly into `k0_5_elf.hthr`'s `_start` driver (512 MiB demand-paged BSS, **178,243 B** zero-libc static Linux ELF64 binary emitted by `heather export-k0 --emit-k0-5`), removing Rust `wire::encode_bin` from `./k0_5`'s TCB completely.
     - Proved functional machine-code soundness `k0_5_parse_machine_sound` (`MemArenaMatch` + `MemDeclsMatch`), strictly verified in `k0_5_sweep` under `K0 --max-level 3` (0 axioms).
     - Live-verified bare-metal `./k0_5` directly reading raw human-readable `.k0` text certificates via stdin (`core.k0` 21/21 `exit = 0`, `k0_5_elf_bridge.k0` 1.49 MB `1,551` verified / `0` rejected, `k0_alg.k0` 2.99 MB `605` verified / `0` rejected at 2M default fuel).

3. **Gap A3 (CLOSED on `k0/horizon-1`): Closing the `Soundness.lean` ↔ `Consistency.lean` Level Bridge**
   - *Closed:* Added `--max-level N` (`CheckConfig.maxLevel : Option Level`, `exprLevelsWithin`, `declLevelsWithin`) with Rust/Lean parity (`k0_check`, `k0_lean`, `scripts/k0-crosscheck`), and proved unconditional end-to-end executable-checker consistency in `crates/core-kernel/lean/CoreKernel/Spec/CheckConsistency.lean` (`checkEnv_le3_consistent`, `checkEnv_le3_no_empty`, `checkEnv_le3_no_sEmpty`, `checkEnv_le3_no_closed_empty_term`, axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`).

4. **Gap A4 (CLOSED for `bytes_level` + Full `owned_optimized` Optimizing Native Compiler on `k0/owned-optimized`!):** `K0` Fragment vs. Full Heather `Ψ`
   - *Verified Horizon 2 milestones (`scripts/k0-bytes-level-verify`, `scripts/k0-owned-optimized-verify`, `crates/core-kernel/tests/bytes_level_sweep.rs`, 2026-12-14):*
     - **ZERO `IWf` refusals, ZERO `ULam`/`UApp` refusals, ZERO modal DeLaM refusals, ZERO `PairAt`/`InlAt`/`InrAt` spelling refusals, ZERO `k0_check` rejections, ZERO `--max-level 3` rejections** across the entire `bytes_level` + `owned_optimized` elaboration closure (only 6 unused `transition::ForeverN` `M`-codata refusals in unpruned mode).
     - **Backend `bytes_level` 13-root certificate (`scripts/k0-bytes-level-verify`):** `bytes_level_whole` (6) + `bytes_level_arena` (2) + `bytes_level_replay` (2) + `bytes_level_start` (3) — **6,507 / 6,507** strictly verified by BOTH Rust `k0_check` and Lean 4 `k0_lean` `FastCheck` (`--max-level 3`, `diff = 0`, 0 axioms, `15,235,061` wire bytes, SHA-256 `502a4fe774b7c7fb1c5684e927261bc45a47d54418a263e32f2290854ddd61ab`, **13.2s** Lean).
     - **Full `owned_optimized` 7-root certificate (`scripts/k0-owned-optimized-verify`):** `owned_end_to_end_replayed` + `owned_end_to_end_arena` + `placed_replayed_of_all` + `place_replay_tail_step` + `place_replay_tail_nil` + `place_replay_one_of` + `placed_replayed_runs_same` — **14,808 / 14,808** strictly verified by BOTH Rust `k0_check` (`--parallel --jobs 4 --fuel 15000000 --subst-limit 32000000`, **31.4s** — 12.8× faster than serial 6m43.9s, max subst `19,867,512` down 7.3× from `146,865,749`) and Lean 4 `k0_lean` `FastCheck` (`--parallel --jobs 4 --fuel 30000000`, **1m25.5s** — 3.1× faster than 4m21.6s, slowest decl 14.9s down from 47.2s, $O(1)$ `FastEnv` prefix view + unboxed `WhnfEntry` + `UInt64`-packed `sameNode` + `openSizeWithin`-gated `*FastSmall`) with `--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections (`58.9 MB`, warm `heather export k0 --cache` **47.0s** via `export_proofs`-preserving `DeclRecordCache` v5)!
    - **Perf & TCB improvements (`k0/perf-and-tcb`):**
      - Eliminated $O(N^2)$ `fullSlots.extract 0 idx` slicing in Lean 4 `FastEnv` (`CoreKernel/FastArena.lean`, `FastCheck.lean`, `FastParallel.lean`, `Spec/FastReduce.lean`, `Spec/FastSoundness.lean`, `Main.lean` — 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only).
      - Added bounded speculative `--parallel [--jobs N]` (default 4, `#![forbid(unsafe_code)]`, zero external deps, exact serial parity tests), `--progress`, and `--print-roots N` theorem-statement auditing to Rust `k0_check` (`crates/core-kernel/`).
      - Extracted pure-`Nat` arithmetic helpers (`ow_*` in `lib/lang/ownership/sound_take.hthr`) for `cst_call_post_wf`, `cst_call_post_wf_s`, and `take_hold_inv`, slashing peak per-decl substitutions 3.2× (`146.9M → 45.4M`).
      - Added cyclic-import SCC support in `crates/cli/src/export_k0.rs` (preserving `export_proofs` across Wave F's `ordered_field <-> linarith` cycle).
     - *What unlocked it:*
       - **Real verdict-cache soundness bug caught by `K0`:** `K0` rejected `placement_call::CodesAre` on warm cache runs, exposing a stale `OpenQuestion` match on `(at, name, opaque)` without checking `(ctx, ty, body)` plus a missing `gate.abandon` on `session_transaction` rollback — fixed in `crates/cache/src/lib.rs`, `crates/elab/src/session.rs`, and `crates/elab/src/declarations.rs` with regression test `failed_candidate_does_not_poison_same_name_verdict`.
       - **Lifted-tactic context pruning (`prune_local_ctx` in `crates/kernel/src/subst.rs` + `lift_proved`):** strengthened lifted `omega` subgoals from up to 67 enclosing binders down to their transitive dependencies (~4–23 binders), shrinking `owned_optimized.k0` by 7.5 MB and cutting slowest Lean decls >3×.
       - **Bounded worker pool in `k0_lean --parallel` (`--jobs N`, default 4):** bounded peak memory during 15k-decl Lean replays.
       - **Symbolic `Nat::pow`/`BitVec` and `have` cleanup:** replaced 64-bit `bv_decide()` and opaque `NatLit(u64::MAX)` in `bitvec_zero_mask` / `placement` / `placement_leaves` with symbolic `Nat::pow(2, 64) - 1` algebraic proofs (dropping 661 `bv_decide` decls from the closure), replaced `Nat::pow(2, 64)` `omega`/`bv_omega` in `placement_inject::ix64_num` & `placement_walk::word_round`, replaced `omega` with `Nat::le_trans` in `sound_take`, and converted `let`-inlining chains in `placement_routine::routine_straight` and `sound_inv::inv_read_synced` to `have`.
     - **Concrete compiled `owned fn` machine-code certificates (`scripts/k0-owned-concrete-verify`, 2026-12-14):**
       - **System V drop-in `examples/owned-native/dropin.hthr::memchr8`** (`--asm --stack 16384`, 2 routines, 47 B code + 36 B start): all 5 concrete roots (`end_to_end`, `bytes`, `code_bytes`, `runs`, `tracks`) — **15,250 / 15,250** strictly verified in Rust `k0_check` (**36.3s**, `dropin_memchr8_bytes` 2.35s) and Lean 4 `k0_lean` (**1m32.7s** `--jobs 3`, `dropin_memchr8_bytes` 1.9s) with `--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections.
       - **Live static Linux x86-64 ELF64 `examples/owned-native/kernels.hthr::ident_end`** (`--elf --stack 16384`, 2 routines, 89 B code + 36 B start, `4,103 B` ELF live-tested on `"foo bar"` exiting `3`): all 5 concrete roots — **15,397 / 15,397** strictly verified in Rust `k0_check` (**37.5s**, `kernels_ident_end_bytes` 0.9s) and Lean 4 `k0_lean` (**1m33.8s** `--jobs 3`, `kernels_ident_end_bytes` 2.0s) with `--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections.
       - **Allocating (`Fresh` / bump-arena) live static Linux x86-64 ELF64 `examples/owned-native/fresh.hthr::echo_fresh`** (`--elf --stack 16384`, 1 routine, 220 B code + 36 B start, `4,104 B` ELF live-tested via stdin/stdout pipe): all 5 concrete arena roots (`end_to_end` `EndToEndArena`, `bytes`, `lowered`, `runs` `StartRunsDone`, `tracks` `LowerArenaTracks`) — **15,237 / 15,237** strictly verified in Rust `k0_check` and Lean 4 `k0_lean` with `--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections.
       - **Multi-routine in-place sort `examples/owned-native/nested.hthr::sort_u64`** (`--asm --stack 16384`, 3 routines, 235 B code + 36 B start, `void sort_u64(uint64_t *xs, uint64_t xs_len, uint64_t n);`): all 5 concrete roots — **15,552 / 15,552** strictly verified in Rust `k0_check` (**27s**, `nested_sort_u64_placed_spec` 229 ms) and Lean 4 `k0_lean` (**1m21.8s** `--jobs 3`, `nested_sort_u64_placed_spec` < 0.6 s under 12 GiB virtual) with `--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections.
       - **64-bit SWAR hash-tag kernel `examples/owned-native/swar_table.hthr::key_tag`** (`--asm --stack 16384`, 1 routine, 64-bit FibHash + `0x8080808080808080` constants): all 5 concrete roots — **15,983 / 15,983** strictly verified in Rust `k0_check` and Lean 4 `k0_lean` (`--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections).
       - **Stack-array IEEE CRC-32 drop-in `examples/owned-native/crc.hthr::crc32`** (`--asm --stack 16384`, 3 routines with `0xEDB88320`/`0xFFFFFFFF` constants & 256-word `List::on_stack` table; live C-linked `crc32("123456789") = 0xcbf43926`): all 5 concrete roots — **16,917 / 16,917** strictly verified in Rust `k0_check` and Lean 4 `k0_lean` (`--max-level 3`, `diff = 0`, 0 axioms, 0 skips, 0 rejections).
       - *What unlocked concrete binary replay:* replaced unary `2^32`/`2^64` and `2^8 + to` evaluation in `x86_64_layout.hthr`, `x86_64_asm.hthr`, `bytes_level_start.hthr`, and `c0_{asm,call,ir}.hthr` with ripple-carry `BitVec::sub` and sign-bit/complement checks; replaced `BitVec::resize`'s `ofNat(toNat)` round-trip with bit-level `BitVec::widen_bits` (`bitvec_resize.hthr`, `function_ir.hthr` `Resize`, 65× faster on `4096`); added `Stmt::Word` + `function_ir::ConstWord` binary bit-vector immediate representation (`word64_of_bytes`, `LtPow2` bit-length proofs) eliminating unary `BitVec::ofNat` on arbitrary 64-bit constants (`0xEDB88320`, `0xFFFFFFFF`, `0x9E3779B97F4A7C15`) while keeping `K0` untouched; eliminated unary `2^64 - 1` in `File::sub` via direct bitvector `add_immediate_bv` (`function_ir_lower.hthr`); staged `arena_certificate` via `Program::lower_arena_of_emitted` + `Program::lower_started_arena_of_lower` (`bytes_level_{staged,start}.hthr`, `crates/cli/src/owned/staged.rs`); and raised Lean `whnfMemo` cap `16384 → 262144` (`FastReduce.lean` + `Spec/FastReduce.lean`), eliminating mid-reduction cache thrashing.
   - *Remaining Gap A4 scope:* Two boundaries remain in pure `K0`: (1) 64-bit `bv_omega` (`cutsat_cert`) spec proofs (`dropin::memchr8_span`, not `EndToEnd`); and (2) `M` codata (only needed for infinite-divergence `ForeverN` proofs).

5. **Gap A5 (Substantially Reduced — Verified Caches + 2 GiB BSS Landed): `K0.5` Runtime Performance & Memory Scaling**
   - *Today:* `K0.5` (`198,628` B ELF, **2 GiB** demand-paged BSS, 128 MiB stdin, 20M arena/visited, 200M fuel) now has zero-axiom machine-code-verified batched beta (`subst_many`), a 16,384-slot `subst_lift` memo table, a per-decl WHNF cache, iterative `same_leaf` + lazy delta + `Fst`/`Snd` unroller, and a 3-slot `infer` cache — verified across **9,466/9,466** decls in Rust + Lean 4 (`diff = 0`). Bare-metal `./k0_5` now passes focused `k0_alg_check_sound` (`847/847`, `exit = 0`, `28.43s`), `4,056/4,204` on full `k0_alg` (`1` skip, `86.95s`), and **`8,912/9,466` (`94.1%`)** on its own 95.4 MB 9-root self-check (`50` skips, `0` rejections, `582.87s`).
   - *Remaining fix:* Reset `arena_len` back to the parsed baseline `n_nodes` at the end of each declaration (per-decl arena reclamation) so temporary reduction nodes don't cumulatively exhaust the 20M-node arena across 9,466 declarations, plus an optional verified conversion memo table.

### Tier B — Specification & Architecture Alignment Gaps

6. **Gap B1: Two Parallel Verified Compiler Stacks (`C0`/`c0_high` vs. `bytes_level`/`owned fn`)**
   - *Today:* `C0`/`c0_high` is strictly `K0`+Lean-verified, small, simple, and unoptimized; `bytes_level` is `Ψ`-verified, optimizing, richer (`Fresh`, stack arrays, byte/word ops, regalloc/coalescing), and much larger.
   - *Risk:* Duplicating compiler/optimizer/ISA work across two stacks.
   - *Resolution:* Treat `C0`/`c0_high` strictly as the **minimal bootstrap compiler** needed to compile & prove `K0.5`/`K1`, and use `K1` to verify `bytes_level` itself! Once `bytes_level` is `K1`-verified, `bytes_level` becomes the single verified optimizing compiler for everything (including compiling future faster `K_full` binaries).

7. **Gap B2: Lean `Wire.lean` Parser & Theorem Statement Auditing**
   - *Today:* `Soundness.lean` starts from `decls : Array Decl` (post-`Wire.decode`), not raw UTF-8 bytes of a `.k0` file. Even with a verified parser, a proof checker only certifies that *the theorem written in the certificate* holds — a human (or verified pretty-printer) must inspect the theorem statement in `.k0` to confirm it says what they think it says (no vacuous preconditions, no hidden `False → ...`).
   - *Fix:* Keep `.k0` human-readable, add a tiny verified theorem-statement pretty-printer / specification checker for top-level roots, and optionally prove `Wire.decode` total/injective in Lean.

8. **Gap B3: Rust `k0_check` Is Not Formally Proved Equal to `k0_lean`**
   - *Today:* `k0_lean` is proved sound in Lean; Rust `k0_check` is empirically cross-checked (`diff = 0`).
   - *Note:* This is **not a TCB blocker** whenever you run `k0_lean` (or a future proved `K0.5`) on the final certificate — Rust `k0_check` is then a fast development check. The Lean run's own file reader, `Main` and `--parallel` pool are not covered by its theorem ([issue](../../issues/k0-lean-driver-and-decoders-unproved.md)).

### Tier C — Irreducible Physical & Boundary TCB (Audit + Differential Testing Only)

9. **Gap C1: x86-64 ISA Model (`lib/std/arch/x86_64/`) vs. Real Intel/AMD Silicon**
   - No formal proof can reach inside silicon; trust comes from keeping instruction encoders/semantics small, canonical, and continuously differentially tested against GNU `as` and live CPU execution (as `x86_64.hthr` already does).
10. **Gap C2: Linux Kernel ELF64 Loader & Syscall ABI (`SYS_read`/`SYS_write`/`SYS_exit`)**
    - `k0_5_elf.hthr` proves header layout and terminal `SYS_exit` register setup; Linux's kernel actually loading the `PT_LOAD` segments and executing syscalls is part of the OS TCB.
11. **Gap C3: Lean 4 Kernel / Compiler (`lake` + C/LLVM) & Host Hardware**
    - Using **independent roots** (Lean 4 `k0_lean` + Rust `k0_check` + verified bare-metal `./k0_5` compiled without LLVM/gcc/libc) directly mitigates single-toolchain / Ken Thompson trusting-trust risks!

---

## 4. Roadmap to the End Goals

### Horizon 1 — Zero-Gap Verified Native `K0` Bootstrap (`K0.5` → `K1`)
*Goal: A standalone zero-libc x86-64 ELF64 binary whose **functional type-checking soundness** is formally proved in `K0` + Lean 4, accepting human-readable `.k0` files directly, and self-verifying its own soundness proof.*

The standalone checker already accepts text certificates. Its input and arena
limits are distinct from the host checkers’ resource budgets. Three tasks
remain for this goal.

1. *(Done!)* Discharged all 71 `K0AlgMeta` obligations (**71 → 0**) constructively in Heather via Token-Set `D_∞`.
2. *(Proved, with open hypotheses: [trust-claims §6](trust-claims.md))* Connected the full Linux `_start` read/parse/arena/check/write/exit trace on `k0_5_elf_prog()` (`k0_5_start_strict_sound` / `k0_5_start_strict_sound_le3`), verified the cached, batched-beta, 2 GiB BSS checker across **9,466/9,466** decls in Rust + Lean 4 `FastCheck` (`diff = 0`), and achieved native `exit = 0` on focused `k0_alg` (`847/847`, `28.43s`) and `8,912/9,466` (`94.1%`) on the full 95.4 MB self-check.
3. Add per-declaration arena reclamation (and optional conversion memoization) in [`issues/k0-5-whnf-conv-cache-and-fuel.md`](../../issues/k0-5-whnf-conv-cache-and-fuel.md) so the bare-metal ELF reaches `exit = 0` on its full 9,466-decl self-check certificate.

### Horizon 2 — Independent Verification of the Optimizing Compiler (`bytes_level`) & Production Libraries
*Goal: Every zero-axiom `owned fn` / `bytes_level` / `SparseSet` / `SwissTable` / drop-in `.o` proof is independently re-checkable by `K0`/`K1` + `k0_lean` + verified `./k0_5`.*

1. *(Done!)* **Audited & Verified the Full `bytes_level` Optimizing Native Compiler (`scripts/k0-bytes-level-verify`, `bytes_level_sweep.rs`):**
   - **6,507 / 6,507** declarations across `bytes_level_whole` (6 roots), `bytes_level_arena` (2 roots), `bytes_level_replay` (2 roots), and `bytes_level_start` (3 roots) strictly verified in both Rust `k0_check` and Lean 4 `k0_lean` `FastCheck` (`--max-level 3`, `diff = 0`, 0 axioms, 13.2s Lean).
2. *(Done for generic `owned_optimized` + 6 concrete compiled kernels including `crc32` & `key_tag`!)* **Full `owned_optimized` Frontend & Concrete Binary Certificates Verified (`scripts/k0-owned-optimized-verify`, `scripts/k0-owned-concrete-verify`):**
   - Generic compiler stack: **14,808 / 14,808** declarations across `owned_end_to_end_replayed`, `owned_end_to_end_arena`, and staged placement/replay combinators strictly verified in Rust `k0_check` (31.4s) and Lean 4 `k0_lean` `FastCheck` (1m25.5s, `--max-level 3`, `diff = 0`, 0 axioms, max subst 19.9M).
   - Concrete compiled programs (`scripts/k0-owned-concrete-verify`): drop-in System V `dropin::memchr8` (**15,250 / 15,250**), live-run static Linux ELF64 `kernels::ident_end` (**15,397 / 15,397**), allocating arena ELF64 `fresh::echo_fresh` (**15,237 / 15,237**), 3-routine `nested::sort_u64` (**15,552 / 15,552**), 64-bit SWAR `swar_table::key_tag` (**15,983 / 15,983**), and stack-array IEEE `crc::crc32` (**16,917 / 16,917**, live C-linked `crc32("123456789") = 0xcbf43926`), all `diff = 0`, 0 axioms, 0 skips, 0 rejections. Next: export combined Anchor A + Anchor B (`lift-obj`) drop-in equivalence certificates to `.k0`.
3. **Converge Compiler Pipelines (Closes Gap B1):**
   - `bytes_level` is now strictly `K0` + Lean 4 verified and can compile future native checkers (`K1` / `K_full`) with full optimizations (coalescing, LICM, CSE, `Fresh` arena), retiring the need to optimize `C0`.

### Horizon 3 — Full Heather `Ψ` Kernel Trust (`K_full` / DeLaM) & Ecosystem Goals
*Goal: Eliminate the 59k-line Rust `crates/kernel` from the TCB even for modal/codata proofs, while scaling Heather-in-Heather and Verified Linux drop-in `.o` replacement.*

1. **Declarative DeLaM `Spec` + Soundness of Fast Accelerations:**
   - Extend `Spec` to full 4-layer DeLaM (`□`, `CtxPi`, `TyPi`, `IWf`, `M` codata, code recursor) in Lean / `K1`.
   - Prove the operational accelerations of `crates/kernel` (`Eval`/`Val`, `NatRun`/`BitRun`, δ-lazy `Passed`, `ClosedPairs`) sound against `Spec` (expanding `lib/kernel_model/`).
2. **Heather-in-Heather & Self-Hosting:**
   - Move reflector, planner, certgen, and core tactic engines (`EGraph`/`grind`, `simp`, `omega`, `Wp`) into Heather on `Snapshot` + `AtomTable`, compiled natively via `bytes_level` → `crates/linked`.
   - Growable arena buffers (`Vec`/handles on `Fresh`), intricate verified data structures (SWAR `SwissTable`, Eytzinger, compressed e-graphs), and self-hosted lexer/parser/compiler frontends.
3. **Verified Linux & Drop-in `.o` Replacement:**
   - Finish remaining GCC 13 ISA census ranks (memory ALU operands, `ADC`/`SBB`, `66` prefix, word `MOVZX`, `LEA32`), D4 loop-invariant inference, and concrete-run loop counterexamples in `heather audit-obj`.
   - Compose Anchor A (`owned fn` `EndToEnd`) with Anchor B (`lift-obj` `Site::Returns`) into single byte-to-byte drop-in theorems — and export those certificates to `.k0` so third parties can verify drop-in `.o` equivalence with `k0_lean` or bare-metal `./k0_5` without trusting Heather's Rust codebase at all.

---

## 5. Recommended Next 3 Concrete Moves

The native checker now parses text certificates directly. The following work separates certificate replay from the remaining proof obligations.

1. **Per-decl arena reclamation for `K0.5` self-check (Gap A5).** The verified cached 2 GiB BSS ELF (`198,628` B, **9,466/9,466** Rust+Lean `diff = 0`) already verifies `847/847` (`exit = 0`) on focused `k0_alg` and `8,912/9,466` (`94.1%`) on its own 95.4 MB self-check. Resetting `arena_len` to `n_nodes` between declarations (`issues/k0-5-whnf-conv-cache-and-fuel.md`) will close the remaining cumulative `arena_oom` skips to reach bare-metal `exit = 0` self-verification.
2. **Export Combined `lift-obj` Drop-In Equivalence Certificates to `.k0`:** Six concrete compiled `owned fn` kernels — including `fresh::echo_fresh`, `nested::sort_u64`, 64-bit SWAR `swar_table::key_tag`, and stack-array IEEE `crc::crc32` (`16,917/16,917`) — now verify end-to-end via `scripts/k0-owned-concrete-verify` (`diff = 0`). Next: export combined Anchor A (`EndToEnd`) + Anchor B (`lift-obj` `Site::Returns`) drop-in `.o` equivalence theorems (e.g. `memchr8`/`crc32` vs GCC `.o`) to `.k0`.
3. **Formalize `LeanTT` in Layer-Free Heather + Proved `K0 ↔ LeanTT` Transfer (Horizon 2 / Independent Verifier):** Using the exact `k0_spec.hthr` + `k0_alg.hthr` pattern (strictly `K0`-verified under `k0-crosscheck --max-level 3`), formalize Lean's core type theory (`LeanTT`) in Heather and prove translation soundness between `K0Spec` and `LeanTT`.
