---
title: Minimal core kernel (K0) and iterative verified bootstrap
status: open
labels: [kernel,metatheory,design]
area: kernel
milestone: [none]
created: 2026-12-05
updated: 2026-12-16
---

## Log

- 2026-12-05: Implemented standalone Rust `K0` (`crates/core-kernel`, ~2,620 LOC, zero
  dependencies, `#![forbid(unsafe_code)]`) with a Russell-style `Expr` sort,
  `Vec`/`Fin`/`nth` derived from `ElimNat`, `.k0` line-oriented DAG wire format,
  and sound fuel-skipping (`CheckConfig::allow_axioms = false`).

  Sweeps (round-tripped through `.k0` wire encode/decode):
  - `lib/std/data/list.hthr`: 870/870 verified, 0 axioms, 0 skipped, 0 rejected.
  - `lib/kernel_model/kernel_runs.hthr`: 4,401/4,441 verified, 0 axioms, 24
    skipped-fuel + 16 skipped-dep (unrelated tactic/mono defs), 0 rejected; all
    five headline theorems (`whnf_inst`, `whnf_inst_settled`, `fold_affine`,
    `fold_affine_peeled`, `fold_sync`) verified.

  Also caught and fixed an `elab` gap (`crates/elab/src/declarations.rs`
  `lift_proved`): anonymous lifted opaque sub-proofs (`aux`) were not recorded
  in `export_proofs`, causing 39 bindings in `kernel_runs`'s closure to appear as
  bodyless axioms to both `K0` and `crates/export`.
- 2026-12-05: Hardened Rust `K0` and built the 100%-total Lean 4 `K0` twin
  (`crates/core-kernel/lean/`, 1,609 LOC, zero `partial`, zero `sorry`):

  - Rust `K0` polish: `MAX_WIRE_DEPTH = 2048` in `wire::decode`, runtime `Budget`
    depth cap, `Sigma`/`Pi` newer-head chase before η, sharing-preserving
    `subst.rs` (`map_children_if_changed`, cutting `kernel_model.k0` from 0.65s to
    0.24s), structural hash-consing + dependency-cone `prune` in `wire.rs`, and
    standalone `k0_check` CLI binary.
  - Rust `k0_check` and Lean 4 `k0_lean` match 100% identically (`--strict`,
    `allow_axioms = false`) on `std_list.k0` (870/870, 0.14s / 0.21s),
    `kernel_model.k0` (242/242, 0.24s / 0.67s), `std_itree.k0` (15/15, tier-2 `W`),
    and `std_world.k0` (18/18, `Squash`/`UnsquashEmpty`). On unpruned
    `std_creal.k0` (6,449 decls), `k0_lean` verified 5,549 with 0 rejected.
  - Documented remaining sharp edges in
    `docs/kernel/core-kernel-bootstrap-design.md` §4.5 (notably unmetered
    DAG-to-tree expansion inside `subst`/`lift` on unpruned `creal` proofs).
- 2026-12-05: Mechanized K0 declarative Spec, NatLit conservativity, and Lean 4 checker soundness (CoreKernel/Spec/{Reduction,NatLitConservativity,Declarative,Soundness}.lean, 4,612 LOC, zero sorry/warnings, audited via #print axioms); caught and fixed u64::MAX level-overflow edge case in Wf/Supf across Rust and Lean K0.
- 2026-12-05: Resolved Rust K0 shared-DAG perf cliff (O(1) `loose_bvars` short-circuit, dedicated `Budget.subst_fuel = 64 * fuel` with 8-byte `Option<Expr>` recursion, `same_leaf` fast-paths in `conv.rs`): `std_creal.k0` (200k fuel) dropped from >120s (killed) to 10.94s (5,600 verified, 7.1x faster than `k0_lean`), 40-deep diamond DAG DoS test halts in <1ms (`scripts/test -p heather-core-kernel` 14/14 green). In Lean 4, switched de Bruijn indices to `Nat`, added `CoreKernel/Spec/{DeBruijn,Metatheory}.lean` (7,348 LOC total in `Spec/`), proved `lift_noop`/`substAt_noop` (justifying Rust's `loose_bvars`), full de Bruijn algebra, generalized weakening, context conversion, generalized substitution typing/body-congruence, `hasType_mkFin`/`hasType_mkNth`, and `checkDecl_closed`, shrinking `SoundnessMeta` from 27 fields down to 14 pure semantic fields (44-job `lake build` green, zero `sorry`/warnings, `#print axioms` clean).
- 2026-12-05: Proved full βιδ Church-Rosser confluence, discharged `subjectReduction`/`typeUniqueness`/`envClosed`, proved `SEq`+`NatLit` conservativity, and expanded Rust↔Lean sweeps (including x86_64 semantics):
  - `CoreKernel/Spec/Confluence.lean` (1,077 LOC): full parallel-reduction + Takahashi complete-development confluence (`parRed_diamond`, `parRedStar_confluence`, `convPar_churchRosser`, `reduces_confluence`) and unconditional βιδ type-former injectivity/disjointness for `ConvPar`.
  - `CoreKernel/Spec/Soundness.lean` (4,196 LOC) + `Metatheory.lean` (1,585 LOC): completed 38-constructor `HasTypeInv`, proved `EnvWellTyped.envClosed`, `typeUniqueness`, and full 26-rule `subjectReduction_step`/`subjectReduction` (including `iotaW`/`iotaWf`), shrinking `SoundnessMeta` to 13 semantic fields.
  - `CoreKernel/Spec/SEqConservativity.lean` (586 LOC): unconditional syntactic conservativity of `SEq`/`SRefl`/`sEqIrr` into `Squash (Id ...)` (zero `SoundnessMeta`), combined `NatLit`+`SEq` conservativity (`natLit_sEq_conservative`), and `checkDecl_pure_sound`. Total `CoreKernel/Spec/`: 9,679 LOC, 50-job `lake build` green, zero `sorry`/warnings, all 26 headline theorems clean under `#print axioms`.
  - Expanded sweeps (`lib/std/algebra/semiring.hthr`, `lib/std/text/utf8.hthr`, `lib/std/arch/x86_64/x86_64_asm_runs.hthr`): caught and fixed unary `Succ`/`NatLit` recursion depth cliff in Rust `conv.rs`/`check.rs` (`2^11 = 2048` / `2^16 = 65536` now peel iteratively in O(1) stack depth); `scripts/test -p heather-core-kernel` 17/17 green; 100% `--strict --print-verified` parity between `k0_check` and `k0_lean` across all 7 certificates including `std_x86_64_asm_runs.k0` (851/851 verified in 114ms Rust / 283ms Lean).
- 2026-12-05: Completed unconditional Lean 4 soundness (0 semantic axioms), standalone `heather export-k0` CLI, and Rung 1 `C0` micro-compiler + first `K0.5` x86-64 component:
  - **Lean 4 unconditional `checkEnv_sound` (40,839 LOC in `CoreKernel/Spec/`)**: caught and fixed an untyped-`DefEq` spec collapse bug by refactoring `Declarative.lean` to typed `CtxWF`/`HasType`/`DefEqTy`/`DefEq`; added Scott `D∞` `DomainModel.lean` (9,198 LOC, proving `Sort 0 ≢ Sort 1`, `0 ≢ 1 : Nat`, and all level injectivities), staged logical relation `Inversion.lean` (8,333 LOC), and 3-way Fundamental Lemma `Fundamental.lean` (10,187 LOC, discharging all 7 structural type-former injectivities); collapsed `SoundnessMeta` from 13 semantic fields → 0 semantic axioms and proved unconditional `checkEnv_sound` / `checkEnv_wellTyped` with zero hypotheses (59-job `lake build` green, zero `sorry`/warnings, `#print axioms` clean).
  - **Standalone `heather export-k0` CLI (`crates/cli/src/export_k0.rs`)**: deduplicated `tests/library_sweep.rs` onto `heather_cli::export_k0` while keeping `crates/core-kernel` zero-dependency.
  - **Rung 1 `C0` micro-compiler + `K0.5` DAG validator (`lib/c0/`, 3,101 LOC)** + `try_meet_before_eta` upgrade (Rust `conv.rs` & Lean `Check.lean`/`Soundness.lean`): verified straight-line arithmetic/selects (`c0.hthr`, 755/755), `if_nz` + `while_nz` loops (`c0_asm.hthr`, 1,244/1,244), flat 64-bit word loads/stores & pointer-walking loops (`c0_mem.hthr`, 1,387/1,387), `CALL`/`RET` subroutines (`c0_call.hthr`, 1,336/1,336), and the first `K0.5` x86-64 component `k0_5_dag.hthr` (1,456/1,456, 301 B `.k0` DAG acyclicity validator verified on live x86-64 silicon against its own 65,578-node `k0_5_dag.k0` certificate). **100% Rust↔Lean `--strict --print-verified` parity (diff = 0)** across all **12 strict certificates**.
- 2026-12-10: Horizon 1 Gaps A1 and A2 closed and merged to `master` (`a6f8b0549`):
  - `k0_5_parse` wired directly into `k0_5_elf.hthr` `_start` (178,243 B zero-libc static Linux ELF64 natively parsing raw `.k0` text on stdin; zero Rust `.k0b` encoder in TCB) with `k0_5_parse_machine_sound` verified in `k0_5_sweep`.
  - Pure zero-axiom algorithmic-to-declarative metatheory `lib/c0/k0_alg.hthr` (`613/613` Rust↔Lean `diff = 0` under `--max-level 3`).
  - All checker modules (`k0_5_{arena,core,conv,check,check_env}`) ported to `c0_high`, proved sound via `c0_high_hoare`, and composed on `k0_5_elf_prog()` in `lib/c0/k0_5_elf_sound.hthr` (`k0_5_elf_sound`, `k0_5_elf_sound_le3`, `k0_5_elf_binary_complete`: `no axioms`, `4,289/4,289` exported with `0` refused; ELF code/BSS/memory bridge `1,554/1,554` Rust↔Lean `diff = 0`).
  - Follow-up issues filed: [[k0-lazy-delta-and-head-congruence]], [[k0-5-whnf-conv-cache-and-fuel]], [[k0-5-check-env-cold-cache-and-start-syscall]], [[c0-high-hoare-vcgen-tactic]], [[k0-bytes-level-whole-verification]].
- 2026-12-14: **71 → 0 `K0AlgMeta` obligations + unconditional 9-root K0.5 & Linux `_start` replay + 100× faster `k0_lean` `FastCheck`!**
  - Completed constructive Token-Set `D_∞` in Heather (0 axioms, 0 `Classical`, 0 `funext`, strictly `--max-level 3`): Phase 1 (`k0_domain_{tok,proj,eval*}.hthr` → `empty_inj`, `sempty_inj`, `sort_inj`, `unit_inj`, `wf_level_inj`, 9 → 7), Phase 2 (`k0_lr_{subst,rel,inv*}.hthr` → token-indexed logical relation & 5-way `RelInvAt`), Phase 3 (`k0_fund_*.hthr` → Fundamental Lemma & all 7 structural injectivities, 7 → 2), Phase 4 (`k0_uniqueness.hthr`, `k0_red_sound.hthr` → `k0_soundness_meta_of_env_wf`, **2 → 0**). Dropped `K0AlgMeta`/`hmeta` completely from `k0_alg.hthr`, `k0_5_elf_sound.hthr`, `k0_5_start_elf_stages.hthr`, and `k0_5_start_sound.hthr`.
  - Built pure arena-backed `UInt32` `NodeId` Lean 4 `FastCheck` (`CoreKernel/Fast*.lean` + `Spec/Fast{Subst,Reduce,Soundness}.lean`, 0 `sorry`/`unsafe`/`implemented_by`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`) with live `--progress` / `--print-slow` on `stderr`, cutting full Lean replays from 36m–>2h down to ~2m.
  - Trimmed all 13 K0 fuel skips in `k0_5_start_sound` and verified the unified **9-root unconditional K0.5 + Linux `_start` syscall-trace closure** in both Rust `k0_check` and Lean 4 `k0_lean` `FastCheck`: **9,006/9,006 verified (`diff = 0`, 0 axioms, 0 skips, 0 rejections, 139.4s Lean, SHA-256 `5859d5a486c2caca641def886ad2fe9e856a39d13f10e1df4f0be31ab440fb0c`)**.
- 2026-12-13: Discharged 5 more `K0AlgMeta` obligations (**14 → 9**): proved `K0SortValidity` from `K0EnvWF` (`lib/c0/k0_sort_valid.hthr`), completed all 8 `DefEq` rule groups for full `k0_def_eq_regular_of_env_wf` (`lib/c0/k0_regularity.hthr`, 689/689 Rust+Lean `diff = 0`), and proved all 4 W/Wf step formation & transport lemmas (`lib/c0/k0_w_step.hthr`, 661/661 Rust+Lean `diff = 0`), retiring `K0AlgMetaConv2` and `K0AlgMetaWf`. Wired into `k0_alg.hthr` (**1,134/1,134** Rust+Lean `diff = 0`) and refreshed the full 7-root `k0_5_elf_sound` strict `--max-level 3` Rust+Lean replay (**5,207/5,207**, `diff = 0`, 0 axioms, 0 skips, 0 rejections, SHA-256 `4fde847633c7aa127ed437f9316131f117cf20c8093dedf4b9a8c9842b777a82`). Also proved end-to-end Linux `_start` syscall-trace soundness for the strict `.k0` text path (`lib/c0/k0_5_start_{helpers,elf_stages,sound}.hthr`: `k0_5_start_strict_sound` / `k0_5_start_strict_sound_le3`, 0 Heather axioms, 5,795 decls exported with 0 refused / 0 rejected; 13 fuel skips remain before strict K0 replay).
- 2026-12-12: Removed both substitution congruence fields and `supf_cs_conv`, leaving 14. [Local regularity proofs](../docs/kernel/k0-metatheory.md#regularity-in-progress) cover three of the eight rule groups. Fixed a model mismatch in which `Unit(max + 1)` could be typed at an invalid sort. The four affected primitive typing and inference rules now consume word bounds. The machine proof derives them from the arena. [Strict replay](../docs/kernel/k0-metatheory.md#focused-replay) checked all four focused exports in Rust and Lean. The original seven-root replay predates the level fix.
- 2026-12-12: Typed substitution, context conversion and five applications removed eight more fields from `K0AlgMeta`, leaving 17. The [strict level-3 replays](../docs/kernel/k0-metatheory.md#focused-replay) agreed in Rust and Lean on 491/491 structural and 850/850 algorithmic declarations. The native checker verified 491/491 and 836/850 on the same inputs.
- 2026-12-12: Proved prefix transport, declaration closedness and weakening at arbitrary depth in Heather. Removed weakening and four branch formation requirements from `K0AlgMeta`, leaving 25. The [strict level-3 replays](../docs/kernel/k0-metatheory.md#focused-replay) agreed in Rust and Lean on all 432 structural and 777 algorithmic declarations. The closures overlap.
- 2026-12-12: Reduced the Heather `K0AlgMeta` premise from 71 to 30 fields. The [proof inventory](../docs/kernel/k0-metatheory.md) maps the remaining fields to Lean. Both independent checkers accepted the two revised algorithmic environment roots and their dependencies (690/690, strict level 3, identical lists). The earlier seven-root replay covers the preceding machine-code proof snapshot.
- 2026-12-16: Trust audit of the K0 stack (`docs/kernel/trust-audit-2026-12.md`). Findings are owned by [[k0-5-start-theorem-vacuous-hdom]], [[k0-5-elf-bytes-unbound]], [[k0-5-law-records-uninstantiated]], [[k0-5-input-validation]], [[k0-lean-driver-and-decoders-unproved]], [[k0-replay-automation-and-pins]], [[k0-check-cli-hardening]], [[k0-differential-testing]] and [[trust-claims-drift]].
