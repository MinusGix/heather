# Area 6: Kernel and Trust

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 55 / 55 files (`64,309` lines, 0 unread)
- **Opponent pass:** 10 findings challenged; **0 full findings removed** (1 sub-claim disproved in `K-05`: CLI statement print-back was already missing pre-cutover), **2 reclassified** (`K-01`: B → A; `K-07`: C → D for withheld gluing, with `unseal.rs` noted separately as A), **8 confirmed** with exact line/count corrections.

---

## Findings

### K-01 — Lean 4, Rocq/Coq, and `lean4export` NDJSON proof export removed with no K1 replacement
- **Class:** A (opponent pass reclassified B → A: `docs/kernel/k1-cutover-plan.md:68` swept `crates/export` into the blanket legacy crate deletion with no K1 rebuild plan in Phase 4 or `docs/trust-base.md`; `issues/heather-proof-export.md` and `issues/export-ndjson-third-party-kernels.md` are stale pre-cutover issues untouched since 2026-12-17)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `crates/export/` (14 files, 3,300 lines in `src/{lib,share,wf}.rs`, 5 preludes `prelude/{Hx.lean,Hx.v,HxKernel.lean,Import.lean,Ndjson.lean}`, 5 probes) exported checked Heather declarations to Lean 4 source, Lean 4 direct-kernel `.hxk` DAGs (`Environment.addDeclCore`), `lean4export` NDJSON (for third-party Lean kernels Rocq4All, nanoda, con-leche), and Rocq/Coq (`Hx.v`), with native inductive `Wf` realization (`wf.rs`).
- **What happens today:** `crates/export` is deleted; no K1 exporter to Lean, Coq/Rocq, or NDJSON exists. `scripts/export-recheck:91,107-109` remains in the repo broken, still invoking `scripts/test -p heather-export` and copying `crates/export/prelude/*`.
  - Searches: (1) `grep -rnE "heather-export|HxKernel|print_kernel" crates/` → 0 hits; (2) `grep -rniE "ndjson|lean4export|rocq|coqc|Exported\.lean" crates/` → 0 hits; (3) `grep -rnE "addDecl|Require Import" crates/ scripts/` → only stale comments in `scripts/export-recheck:12,20`.
- **Who used it:** External proof-verification workflow (`scripts/export-recheck`), `crates/export/tests/` (4 test suites).
- **Why it matters:** No third-party proof assistant or independent Lean/Coq kernel can re-check a K1 Heather library today.
- **How to get it back:** Rebuild `crates/k1-export` from K1's nominal `IndBlock`/`CoIndDecl` wire format to Lean 4 `.hxk`/NDJSON and Rocq (size: medium–large; cleaner than legacy because K1 already has native inductives).
- **How sure:** Certain.

### K-02 — Per-declaration transitive axiom provenance (`heather axioms`) and kernel-backed `--deny-axioms` replaced by file-level AST scan + bare replay integer
- **Class:** C (partly there, substantially weaker)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `heather axioms <target> <files>` (`crates/cli/src/main.rs:519,2766-2828`) computed per-declaration transitive axiom dependencies from checked terms and printed deterministic shortest paths (`a -> b -> axiom`). `--deny-axioms` (`crates/cli/src/main.rs:1744-1756,1849`) queried checked `elab.axiom_violations()` (allowing unused axioms in a file) and `heather.toml` supported `[policy] deny-axioms = true`.
- **What happens today:** No `heather axioms` subcommand exists (`crates/k1-cli/src/lib.rs:106-178`). `heather check --deny-axioms` (`crates/k1-cli/src/check.rs:84-89,131-139`) scans parsed AST `Item::Axiom` (`crates/k1-modules/src/lib.rs:47-58`) rather than asking the kernel (`docs/trust-base.md:114-116,281`). `heather replay` (`crates/k1-cli/src/replay.rs:20-39`, `crates/k1-modules/src/reference.rs:79`, `crates/k1-arena/src/replay.rs:40-43`) prints only a bare integer `axioms: N` with no names, no paths, and no `--deny-axioms` flag.
  - Searches: (1) `grep -rnE 'AxiomReport|axiom_provenance|"axioms"' crates/` → only JSON summary count `"axioms"` in `check.rs`, `replay.rs`, `build/owned.rs`; (2) `grep -rnE "deny-axioms|deny_axioms" crates/` → only `k1-cli/src/{check.rs,help.rs,lib.rs}`; (3) `grep -rnE "Decl::Axiom|Item::Axiom|transitive.*axiom" crates/` → AST scan and integer counts only.
- **Who used it:** `crates/elab/tests/axiom_provenance.rs`, `heather axioms`, CI `--deny-axioms` gates.
- **Why it matters:** `--deny-axioms` trusts the parser rather than the kernel, rejects files containing unused axioms, and cannot trace which theorem depends on an axiom.
- **How to get it back:** Rebuild over K1's `Const(id)` dependency graph (`k1-modules/src/reference.rs:76-95` already walks `mentions()` for unfinished proofs) and add `heather axioms` + `replay --deny-axioms` (size: small–medium).
- **How sure:** Certain.

### K-03 — Built-in process resource limits (`--limits`, `HEATHER_LIMITS`) removed; `k1` and `k1-arena` lack a byte cap; `check` has no `--fuel` flag
- **Class:** C (partly there: `scripts/capped` provides an external `ulimit` wrapper and `k1-arena` bounds table rows, but in-process limits and byte caps are gone)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `crates/cli/src/{limits.rs,rails.rs}` enforced `--limits`, `HEATHER_LIMITS`, and `.heather/config.toml` via `setrlimit` (`RLIMIT_AS`/`RLIMIT_CPU` with 2s soft `SIGXCPU` margin to report the active declaration). `crates/kernel/src/eval.rs:79,444` enforced `ARENA_BYTES_LIMIT = 2 << 30` (2 GiB).
- **What happens today:** `k1-cli` has no `--limits` flag and reads neither `HEATHER_LIMITS` nor `.heather/config.toml` (`CLAUDE.md:48-51`); `scripts/capped:1-18` wraps runs externally via `ulimit` (hard kill with no declaration name). `heather check` has no `--fuel` flag (`crates/k1-cli/src/lib.rs:103-104`). Neither `crates/k1` (`crates/k1/src/lib.rs:5`: *"Fuel is a work counter, not a byte cap"*) nor `crates/k1-arena` has a byte cap (`k1-arena/src/value.rs:121-126` bounds table counts `MAX_CELLS = 1 << 26`, `MAX_FRAMES = 1 << 22`, `MAX_WORDS = 1 << 14`). Also, `heather replay --arena --fuel N` applies `N` across the whole file (`crates/k1-arena/src/replay.rs:9-10,35-51`), whereas ref `heather replay --fuel N` resets `N` per declaration (`crates/k1-modules/src/reference.rs:23-25`).
  - Searches: (1) `grep -rnE "HEATHER_LIMITS|--limits|RLIMIT_AS|setrlimit" crates/` → 0 hits; (2) `grep -rnE "ARENA_BYTES_LIMIT|SIGXCPU|MAX_CELLS" crates/` → only `MAX_CELLS` in `k1-arena/src/value.rs`; (3) `grep -rnE "config\.toml|--fuel|ulimit" crates/` → `--fuel` only on `replay`, `k0_check`, `k0_lean`.
- **Who used it:** Every `heather` run, CI/agent safety rails (`CLAUDE.md:45-52`).
- **Why it matters:** Direct `heather` invocations without `scripts/capped` can OOM the machine, and `heather check` cannot tune fuel per run.
- **How to get it back:** Add `--limits` (or keep `scripts/capped`), add `--fuel` to `check`, and unify per-decl `--fuel` in `k1-arena::replay` (size: small–medium).
- **How sure:** Certain.

### K-04 — Production bridge to Lean-proved-consistent `K0` (`heather export k0`, bare-metal `K0.5` ELF) gone; `heather replay` leaves word/`bv_decide`/`native`/`x86` gaps
- **Class:** C (`crates/core-kernel` including `k0_check` and `k0_lean` + `crates/k1-k0-check` are retained, and `heather replay` + `lib/k1` were added, but no production K1 library reaches a Lean-proved-consistent kernel)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `heather export k0` (`crates/cli/src/export_k0.rs`, 1,937 lines) exported production libraries (`std`, `c0`, `k0_5`, `bytes_level`, `owned_optimized`, 6 concrete kernels) into `K0` (`crates/core-kernel`) and cross-checked them with Rust `k0_check` and Lean 4 `k0_lean` (backed by `CoreKernel/Spec/CheckConsistency.lean`), plus emitted the bare-metal `K0.5` ELF64 checker (`--emit-k0-5`).
- **What happens today:** `crates/core-kernel` (`k0_check` + `k0_lean`) and `crates/k1-k0-check` remain in the workspace (`docs/kernel/k1-cutover-plan.md:67`), but `crates/k1-k0-check/src/lib.rs:1-69` only lowers small closed-universe non-nominal `Decl::Def` test fixtures (panicking on `IndBlock`, `CoIndDecl`, `NatBig`, or universe-polymorphic globals). No `heather export k0` CLI exists, so zero production K1 libraries reach `k0_lean`, and `lean/k1/` does not yet prove consistency for K1 nominal data types (`docs/trust-base.md:89-93`). Five legacy scripts (`scripts/k0-{5-verify,bytes-level-verify,owned-concrete-verify,owned-optimized-verify,crosscheck}`) remain broken on master. Meanwhile, K1's `heather replay` checks mathematics, category theory, and `lib/k1` with 0 axioms, but leaves up to 186–187 of 13,360 `std` word proofs unfinished at 5M steps (`crates/k1-cli/tests/library.rs:107`, `docs/trust-base.md:70-75`), cannot finish `bv_decide` certificates (`docs/trust-base.md:198-204`), and omits `native` and `x86`.
  - Searches: (1) `grep -rnE "export-k0|export_k0|emit-k0-5" crates/` → 0 hits; (2) `grep -rnE "heather_core_kernel|core-kernel" crates/` (excl. `core-kernel`) → only `crates/k1-k0-check/Cargo.toml:9`; (3) `grep -rnE "k0_lean|k0_check|encode_bin" crates/ scripts/` (excl. `core-kernel`) → only the 5 broken `scripts/k0-*` scripts.
- **Who used it:** Full-library independent verification & bootstrap (`scripts/k0-*`, `crates/core-kernel/tests/*_sweep.rs`).
- **Why it matters:** Until `lean/k1/` covers nominal inductives/coinductives and `k1` replay covers words/`bv_decide`/`native`/`x86`, production K1 libraries have weaker formal consistency backing than legacy libraries checked by `k0_lean`.
- **How to get it back:** Complete `lean/k1/` nominal consistency proof + speed up `k1` small-kernel word/`bv_decide` replay (size: large; already on K1 roadmap).
- **How sure:** Certain.

### K-05 — Unbounded `Debug` on `k1::Expr` (lost budget-bounded `fmt.rs`)
- **Class:** A (no cutover doc drops bounded kernel `Debug`; opponent pass narrowed this finding by disproving the CLI statement-printing sub-claim — legacy had no CLI statement printer either, and K1 actually *gained* `elab-v2-arena/src/read_back.rs` + `k1-modules/tests/read_back.rs`)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `crates/kernel/src/fmt.rs:42-46` enforced `NODE_BUDGET = 512` and `DEPTH_BUDGET = 64` on `Debug` for all recursive kernel types (`crates/kernel/CLAUDE.md:5-8`) so `{:?}` could never blow up on shared DAGs, plus streaming `write_exact` (`fmt.rs:138`).
- **What happens today:** `crates/k1/src/expr.rs:58-62` delegates `Debug for Expr` to `#[derive(Debug)] pub enum Node` (`expr.rs:76-111`) with zero node or depth budget — formatting a shared DAG expands it as an exponential tree. (`k1-arena::ExprId(u32)` is a flat index, so the blowup affects `k1::Expr`.)
  - Searches: (1) `grep -rnE "NODE_BUDGET|DEPTH_BUDGET|write_exact" crates/k1 crates/k1-arena` → 0 hits; (2) `grep -rnE "Debug for Expr|Display for Expr" crates/k1 crates/k1-arena` → `crates/k1/src/expr.rs:58`.
- **Who used it:** Test failures, panic messages, and debugging inside `crates/k1` and downstream tests.
- **Why it matters:** A failing `assert_eq!` on two `k1::Expr` DAGs can hang or OOM printing the error message.
- **How to get it back:** Port bounded `Debug` (`NODE_BUDGET = 512`, `DEPTH_BUDGET = 64`) to `crates/k1/src/expr.rs` (size: small, ~60 lines).
- **How sure:** Certain.

### K-06 — Kernel refusal-site locator (`locate_refusal`), debug `SkipVerification`, and 27 kernel stats counters absent/narrowed
- **Class:** C (partly there: `k1-arena::tally` + external differential/damage suites exist, but in-kernel refusal localization, debug self-check skips, and counter tables are gone)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** `crates/kernel/src/typing.rs:604,628` (`locate_refusal`/`locate_type_refusal`) pinpointed the exact refused subterm; `crates/kernel/src/checks.rs:47-50,145-158` (`SkipVerification::{Off,Sampled,Full}`) re-verified optimization skips in debug builds; `crates/kernel/src/stats.rs:165-295` exposed 27 inert observational counters (26 counters + `arena_peak_bytes`).
- **What happens today:** `crates/k1/src/lib.rs:46-58` `Error` has 10 bare variants with no subterm location or expected/actual payload; only 2 `debug_assert!` lines exist across `k1/src` and `k1-arena/src` (no `SkipVerification`); `crates/k1-arena/src/tally.rs:1-62` tracks only definition-open counts/steps/time when enabled.
  - Searches: (1) `grep -rnE "locate_refusal|RefusedSite|SkipVerification" crates/` → 0 hits; (2) `grep -rnE "long-checks|HEATHER_KERNEL_SELF_CHECKS|arena_peak_bytes|conv_out_of_fuel" crates/` → 0 hits; (3) `grep -rnE "pub enum Error|pub mod tally|pub mod stats" crates/k1/src/ crates/k1-arena/src/` → `k1/src/lib.rs:46` and `k1-arena/src/lib.rs:8`.
- **Who used it:** Kernel debugging, `crates/elab/src/refusals.rs`, perf diagnostics.
- **Why it matters:** When elaboration fails to diagnose a kernel rejection, the kernel cannot identify which subterm failed; shortcut bugs in `k1-arena` are caught only by external tests rather than debug-mode self-checks.
- **How to get it back:** Add an optional debug check mode for `k1-arena` shortcuts and subterm path reporting on `Mismatch` (size: small–medium).
- **How sure:** Certain.

### K-07 — Withheld closed-call gluing dropped on purpose (Class D); sealed-proof unsealing (`unseal.rs`) lost without explicit drop (Class A)
- **Class:** D (withheld closed-call gluing) + A (sealed-proof unsealing `unseal.rs`) — opponent pass reclassified from C
- **Area:** 6 (Kernel and trust)
- **What you could do before:**
  - `crates/kernel/src/{withheld.rs,eval/withheld.rs}` kept `interface` definitions opaque at open arguments while gluing them transparently at saturated closed calls.
  - `crates/kernel/src/unseal.rs` lazily unsealed data-carrying opaque theorem proofs when elimination got stuck (`issues/theorem-witness-unfolding.md`).
- **What happens today:** In `crates/k1` (`lib.rs:86,200-204`) and `crates/k1-arena`, `Kind::Opaque` never unfolds. `interface fn` opacity is enforced purely at module import boundaries (`MODULE_OPAQUE` → `reducible: false` in `k1-modules/src/{lib.rs:146,275, storage.rs:553-554}`), with no closed-call gluing and no proof unsealing.
  - **Decision quote for `withheld.rs` (Class D):** `docs/kernel/k1-cutover-decisions.md:6` — *"module-opaque `interface fn` unfolds locally and seals on import with zero kernel changes."*
  - **No drop quote for `unseal.rs` (Class A):** `unseal.rs` is not named in `k1-cutover-decisions.md` or `k1-language-cut-list.md`.
  - Searches: (1) `grep -rnE "unseal|sealed_proof|SealedProof" crates/` → 0 hits; (2) `grep -rnE "withheld|glue_withheld" crates/` → only `priv` visibility errors in `elab-v2-arena`; (3) `grep -rnE "module_opaque|Kind::Opaque" crates/` → strictly opaque `Kind::Opaque` and module-boundary `MODULE_OPAQUE`.
- **Who used it:** `interface fn` modules (Decision #2); opaque data-carrying theorems (`issues/theorem-witness-unfolding.md`).
- **Why it matters:** Keeping `Kind::Opaque` strictly opaque simplifies the kernel TCB, but theorems carrying computational witnesses (e.g. `Σ`) can no longer compute if accidentally marked `theorem` instead of `fn`.
- **How to get it back:** Leave `withheld.rs` dropped per Decision #2; leave `unseal.rs` out of kernel (use `fn` for computational witnesses) or document as an explicit Class D decision.
- **How sure:** Certain.

### K-08 — K1 `CoIndDecl` lacks legacy `Type::M`'s dependent/sum observations and apomorphic `Corec`, bumping `CoTree` to `Sort(1)`
- **Class:** C (partly there: `CoIndDecl` exists, but weaker than legacy `Type::M` and weaker than promised in `docs/kernel/k1-spec.md:94` and `minimal-core-redesign.md:149`)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** Legacy `Type::M` (`crates/kernel/src/term.rs:1155-1161`, `DESIGN.md:386-423`) supported dependent positions `P(i, s)` over observed shapes `s : S` and apomorphic `Corec` returning `X[o] + M(o)`. `lib/std/itree/coitree.hthr:39-43` defined `codata CoTree<R>(E)` directly in `Sort(0)` with `obs(tree(o)) = o` by `refl`.
- **What happens today:** `crates/k1/src/nominal.rs:47-55,394-462` and `crates/k1-arena/src/nominal.rs:48-55` allow only independent product observations (`/// Independent observations in the parameter + index context`) and purely anamorphic `Corec` (returning `state`, not `state + CoInd`). Consequently `lib/std/codata/coitree/core.hthr:13-22,356` must wrap `CoITree` in an existential `struct CoTree<R>(E) { State: Sort, root: State, clock: CoITree(State, R, E) }`, bumping `CoTree` and `Partial<R>` up to `Sort(1)`.
  - Searches: (1) `grep -rnE "MSig|CorecVal|Type::M" crates/` → 0 hits; (2) `grep -rnE "CoIndDecl|fn coind|fn add_coind" crates/k1/src/ crates/k1-arena/src/` → independent fields only; (3) `grep -rnE "earlier fields|apomorphism|Independent observations" crates/ docs/kernel/k1-spec.md` → confirmed.
- **Who used it:** `lib/std/itree/coitree.hthr`, interaction-tree & partial-function modules (`lib/std/codata/coitree/`).
- **Why it matters:** Universe-bumping `CoTree` to `Sort(1)` breaks small-universe composability for interaction trees and `partial fn`.
- **How to get it back:** Extend `CoIndDecl` with dependent earlier-field observations (or sum-shaped coinductives) and apomorphic `Corec` (size: medium–large; requires updating `k1`, `k1-arena`, and `lean/k1/`).
- **How sure:** Certain.

### K-09 — Active post-cutover soundness and DoS bugs in `k1-arena` and `k1` on `origin/master` (fixes in flight)
- **Class:** F (new K1 kernel defect introduced post-cutover in `fb0fce902` on 2026-12-22, actively being fixed on `origin/claude/nice-einstein-bw01bs`; cross-ref Area 12)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** Legacy `crates/kernel` had no `Arena::close` slot-overwrite path.
- **What happens today:** On `origin/master`, `crates/k1-arena/src/slots.rs:58-70` (line 69: `entries.iter_mut().take(added).for_each(|e| *e = None);`) wipes already-published later slots back to `None` when `Arena::close` overflows, allowing a definition to be overwritten after theorems were checked against it (`origin/claude/nice-einstein-bw01bs` commit `2de57e746` proves `1 = 0` via this bug and fixes it). Five additional fixes are in flight on the same branch (`80f18555a` late-filled slot shortcut panic, `97c139d12` speculative negative memo leak in `judge.rs`, `67212f5bb` stack overflow in `fast.rs` shortcut chains, `ba6eea229` 1-fuel-per-step `NatBig` DoS in `k1`, `63913e992`/`ab4ec9a08` leading-zero `NatBig` wire parity).
  - Searches: direct inspection of `crates/k1-arena/src/slots.rs:58-70` and `git log --oneline origin/master..origin/claude/nice-einstein-bw01bs`.
- **Who used it:** Every K1 module/elaboration session using `k1-arena`.
- **Why it matters:** A live soundness hole in `k1-arena` on `origin/master` should be merged before relying on `k1-arena` without `k1` replay.
- **How to get it back:** Review and merge `origin/claude/nice-einstein-bw01bs` (size: small, fixes already written).
- **How sure:** Certain.

### K-10 — DeLaM 4-layer modal calculus, Tarski universes, `UPi`, 68-branch `rec.rs`, and anonymous lowering formers dropped on purpose
- **Class:** D (dropped on purpose)
- **Area:** 6 (Kernel and trust)
- **What you could do before:** Legacy `crates/kernel` implemented 4-layer DeLaM (`Var`/`Code`/`Prog`/`Meta`), Tarski `Type`/`Term`/`El`, `UPi`/`ULam`/`UApp`/`Level::Omega`, 68-field code recursor `rec.rs` (5,740 lines), `LocalSubst`/`GlobalSubst`, and anonymous lowering formers `W`/`Wf`/`IWf`/`Vec`/`Fin`/`DVec`/`Sum` + `@`-spellings.
- **What happens today:** Replaced by layer-free Russell MLTT (`crates/k1` 2,240 LOC, `crates/k1-arena` 5,706 LOC) with declaration-level universe polymorphism, nominal `IndBlock`/`CoIndDecl`, and equation-justified `fast.rs`/`words.rs` shortcuts.
  - **Decision quotes:** `docs/kernel/minimal-core-redesign.md:54-60,142-158,179-184` (*"What is OUT (Deleted Permanently): All of DeLaM... Tarski duplication... Anonymous lowering primitives once nominal inductives land: Vec/Fin/DVec/Wf/IWf"*); `docs/kernel/k1-spec.md:9,36` (*"Russell-style, single sort, no Tarski `El` split, no layers/modal operators, no `LocalSubst`/`GlobalSubst`"*).
- **Who used it:** Legacy `crates/elab` and `lib/kernel_model`.
- **Why it matters:** Dropping DeLaM and anonymous lowering shrank the reference kernel from 58.9k LOC to 2.2k LOC and removed the encoding tax.
- **How to get it back:** Leave dropped per design.
- **How sure:** Certain.

---

## Verified Present / Improved

- **Reference kernel TCB shrunk ~26× (`crates/k1` 2,240 prod LOC vs legacy `crates/kernel/src/` 58.9k LOC)** with `#![forbid(unsafe_code)]` and zero runtime dependencies.
- **Built-in parallel reference replay (`heather replay`)** over `K1\0\x02` wire format with zero axioms on math, category theory, and `lib/k1`.
- **Native nominal mutual indexed inductives (`IndBlock`) and definitional-η structs (`StructProj`)** plus declaration-level universe polymorphism (`LevelExpr`).
- **Equation-justified arithmetic and word shortcuts (`k1-arena/src/{fast,words}.rs`)** replacing heuristic fold-step probing (`eval/probe.rs`).
- **`crates/core-kernel` (`K0` + `k0_lean`) and `crates/k1-k0-check`** preserved in the workspace.
- **Lean 4 K1 metatheory (`lean/k1/`)** expanded from 973 to 1,248 public theorems (0 `sorry`, 0 `Classical.choice` in `Gpd*`/`Raw*`/`Nominal`).
- **Heather-in-Heather Rung 1 (`lib/k1/`):** 23 files, 669 declarations, 157 theorems, 0 axioms, replayed by the small kernel.
