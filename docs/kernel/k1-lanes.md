# `K1` Redesign — Codex Cloud Lanes & Handoff Ledger

Status: **ready to launch (2026-12-19)**.
Companion to [minimal-core-redesign.md](minimal-core-redesign.md), [k1-spec.md](k1-spec.md), [syntax-v2-spec.md](syntax-v2-spec.md), and [elab-v2-spec.md](elab-v2-spec.md).

> **Why this file exists:** Any coordinator (or Minus directly if an agent hits usage limits) can see every active branch, Codex session ID, review status, and exact CLI command to resume/queue/review work without losing context.

---

## 1. Verified Codex CLI Commands (`codex-cli 0.179.0`)

Full reference: [codex-cloud.md](../infrastructure/codex-cloud.md).

- **Path on host:** `/home/minus/.local/state/nix/profile/bin/codex`
- **Heather Cloud `--env` ID:** `e73a2867-a264-4794-a2e0-d25300d23cc2~asenvcfg_cc3451a922d0819192d578beb0ececbb`
- **Default config in `~/.codex/config.toml`:** `model = "gpt-6.3-astra"`, `model_reasoning_effort = "high"`.

- **Launch a cloud worker** (non-interactive, JSONL log + final summary file):
  ```bash
  codex exec --cloud \
    --env e73a2867-a264-4794-a2e0-d25300d23cc2~asenvcfg_cc3451a922d0819192d578beb0ececbb \
    -m gpt-6.3-astra \
    --json -o target/k1-logs/<lane>.last.md - < <brief-file> \
    > target/k1-logs/<lane>.jsonl
  ```
  *(Note: `--cloud` rejects local `-c model_reasoning_effort=...` overrides.)*
- **Take over / resume / send follow-ups:**
  - `codex agents` — browse all sessions interactively.
  - `codex exec resume <SESSION_ID> "<follow-up>"` — continue a session.
  - `codex queue --thread <SESSION_ID> --message "<note>" --resume` — queue a message to a running/existing thread.
  - `codex exec fork <SESSION_ID> "<prompt>"` — branch an exploration without disturbing the main thread.
- **Launch a *fresh* reviewer** (proportional to complexity/risk — e.g. definitely for kernel soundness and major elab pieces, optional for trivial edits):
  ```bash
  codex exec --cloud \
    --env e73a2867-a264-4794-a2e0-d25300d23cc2~asenvcfg_cc3451a922d0819192d578beb0ececbb \
    -m gpt-6.3-astra \
    --json -o target/k1-logs/review-<lane>.last.md - < <review-brief>
  ```

---

## 2. Lane Ledger

| Lane | Branch | Scope | Target LOC | Session ID | Status | Fresh Review |
|---|---|---|---|---|---|---|
| **A — `K1-ref`** | `k1/ref` + `k1/ref-fixes` (merged) | `crates/k1` (zero deps, zero accel, `LevelExpr`, `IndBlock`, `CoIndDecl`, typed η/irrel conv, iterative drop, wire replay) | ≤ 4–5k | `6b2678ea-3ad8-83e9-9a40-e4977c7190fa` / `6b2687a6-5804-83ea-9043-891df86cd0c0` | **merged** (`18063c18c` + `c9a4395c0`, 38+1 pass, clippy + wasm32 clean) | audited (`6b268658-...`, critical/high fixed) |
| **B — `syntax-v2`** | `k1/syntax-v2` (merged) | `crates/syntax-v2` (LL(1) + Pratt parser, flat arena AST, interner, zero `\0` sentinels, error recovery, `inst` decls) | ≤ 2.5k | `6b2678fe-7ed4-83e9-af28-a5ffae0da0f9` | **merged** (`e37a2a243`, 10+1 pass, 12.36 MB/s, clippy clean) | spot-checked clean |
| **C — `elab-v2`** | `k1/elab-v2` (merged) | `crates/elab-v2` (decl-scoped metas, undo trail, lazy-δ unifier, head-indexed instances, all 7 thin-slice categories) | ≤ 5–7k | `6b26852e-b52c-83e8-b280-a969637140ca` | **merged** (`9b10181f0`, 20+1 pass, clippy clean) | ready for proportional audit if desired |
| **D — current repo wins** | `perf/elab-quick-wins` (merged `1e54381e1`) | Surgical speed/clarity fixes on today's Heather (`ring.rs::display_type`, double-elabs in `known_guards.rs`/`checking.rs`; deferred `host.rs` worker reuse & `local_edge_law`) | tiny diff | `6b268540-cf9c-83e9-baca-c090cd1340ec` | **merged** (`937c33957`, 3 files +21/-13, 324/324 unit + 17/17 int pass) | spot-checked clean |
| **E — `index-bounds`** | `k1/index-bounds` (merged) | `crates/k1` + `k1-spec.md`: enforce `index_sort <= member.sort` (keep uniform params unrestricted) | tiny diff | `6b269453-40c4-83ea-ba89-fadc4688a0e6` | **merged** (`11dc1d3a4`, 44+1 pass, clippy clean) | covered by review |
| **F — `k1-bench`** | `k1/bench` (merged) | New `crates/k1-bench`: standard repeatable benchmarks for `k1`, `syntax-v2`, `elab-v2` (incl. `100k`/opt-in `1M` decl prefix) | 524 | `6b269465-6618-83e9-a2b0-83d12dc0f0c7` | **merged** (`dc563240e`, 1M decls @ ~0.15 ms/1k & 98 MiB RSS!) | — |
| **Review — `elab-v2` + `k1` conv** | read-only | Fresh audit of `crates/elab-v2` + re-check of `crates/k1/src/{check,level}.rs` | read-only | `6b269474-b270-83e9-8244-9d4f7172a0dd` | **done** (`k1` conv clean; 6 concrete `elab-v2` bugs flagged) | — |
| **G — `ergonomics`** | `k1/ergonomics` (merged) | `syntax-v2` + `elab-v2`: optional `()`, explicit `match` motive, indexed `corec`, clearer span diagnostics, `cong` helper | +61 prod | `6b269484-eec8-83e8-b25e-df38b4c450d8` | **merged** (`b99cb1700`, 73+ pass, clippy clean) | covered by review |
| **H — `elab-v2-fixes`** | `k1/elab-v2-fixes` (merged) | `crates/elab-v2`: fix 6 review bugs + both `k1-bench` cliffs (16.3× wide implicit, **478×** shared-head instances!) | +447/−139 | `6b26992a-82d8-83e9-83f0-deecc04810ff` | **merged** (`a32e1be53`, 89/89 pass, clippy clean) | ready for optional spot-check |
| **I — `metatheory`** | `k1/metatheory` (merged) | `docs/kernel/k1-metatheory.md`: `ZFSet`/`Gpd` soundness, `index_sort <= sort`, `sAcc`/`Fix` verdict, Lean 4 blueprint | 685 doc | `6b269939-00f0-83e9-be16-667003caa0cf` | **merged** (`0efc74e08`, keeps `index_sort <= sort` & `Acc`+`Below`) | — |
| **J — `syntax-v2-polish`** | `k1/syntax-v2-polish` (merged) | `crates/syntax-v2`: AST formatter + round-trip tests, 10k deterministic fuzz suite, flat-1k 41→51 MB/s | +487/−54 | `6b2699b9-985c-83e9-bfe8-35a5be4f70cf` | **merged** (`3ee263a19`, 14+1 pass, clippy clean) | — |
| **K — `scale-design`** | `k1/scale-design` (merged) | `docs/kernel/k1-mathlib-100x.md`: mmap decl store, lazy cutoff, flat `ExprId` arena, Heather-in-Heather roadmap | 454 doc | `6b2699c9-7900-83e9-b344-ee889e29f0d0` | **merged** (`e72253b09`) | — |
| **L — `runtime-gen-ipc`** | `perf/runtime-generator-ipc` (merged) | Legacy Heather: cut generator reply handles −74.3% / peak −79.0% (`host.rs` + `run/src/lib.rs`) | +60/−49 | `6b2699d9-9724-83e9-aa34-ed6b4f9240f0` | **merged** (`bccab5c37`, `HEATHER_READS=check` green) | — |
| **M — `k1-cli`** | `k1/cli` (merged) | New `crates/k1-cli`: `check`/`fmt`/`wire`/`replay`/`parse` with caret spans | 405 | `6b26a122-e0a0-83ea-923d-10003b99b0f4` | **merged** (`c22babc11`, 15/15 pass, clippy clean) | — |
| **N — `real-slice`** | `k1/real-slice` (merged) | New `crates/k1-corpus`: 428 LOC, 128 decls, 56 thms, 0 axioms + `NOTES.md` | 428 .hthr | `6b26a16c-8258-83ea-9366-7965965000cf` | **merged** (`26a6ed3f4`, 7/7 pass + wire/fmt round-trip) | — |
| **Review — `elab-v2-fixes`** | read-only | Fresh audit of `a32e1be53` (`elab-v2`) | read-only | `6b26a17a-2af4-83ea-95ae-1f25aae860c4` | **done** (C1 `Zero => n`, H1/H2, M1–M3 → Lane P) | — |
| **O — `k1-modules`** | `k1/modules` (merged) | New `crates/k1-modules`: `K1S1` segments, opaque cutoff 0/3 downstream, parallel DAG | 804 | `6b26a18a-2668-83ea-9990-e711bd57d0fc` | **merged** (`1e1d6d8e5`, 7/7 pass, clippy clean) | — |
| **P — `elab-v2-round2`** | `k1/elab-v2-round2` (merged) | `crates/elab-v2` + 1-line `k1` (`pub subst_metered`): fix C1, H1/H2, M1–M3 | +453/−125 | `6b26a298-3bd4-83e9-a63f-32e1eaabc0e3` | **merged** (`6793450f8`, 102/102 + 140/140 stack green!) | audited (`6b26a8d2-...`, R1–R7 → Lane T) |
| **Q — `api-unify`** | `k1/api-unify` (merged) | `Module::extend_with` (deletes `k1-cli/build.rs`, `k1-corpus` 4.1× faster!) + hole errors + deferred instances | −72 net | `6b26a7ad-34b8-83e9-993e-9edf3fb540de` | **merged** (`2371d4764`, 127/127 + clippy clean) | — |
| **R — `arena-proto`** | `k1/arena-proto` (merged) | New `crates/k1-arena`: 24 B flat `ExprId(u32)`, 43× faster drop, −59% RSS, 715× DAG eq, 5.6× wire | 783 | `6b26a7bb-cca4-83ea-bb24-39bad11f80d5` | **merged** (`6ebfaddff`, 5/5 + clippy clean) | — |
| **S — `lean-start`** | `k1/lean-start` (merged) | `lean/k1/`: Lean 4.19.0 `K1.Level` + `K1.Syntax`, **26 checked theorems, 0 sorry** | 449 Lean | `6b26a8c2-e508-83ea-96d2-f924a85550ee` | **merged** (`9cb6ed5c9`, `lake build` + axioms clean) | — |
| **T — `elab-v2-round3`** | `k1/elab-v2-round3` (merged) | `crates/elab-v2`: fix R1–R7 (local open `reduce.rs`, pair-memo eq, instance depth, open synth, `brief`, motive map, mixed-floor cycles) | +440/−61 | `6b26aa17-8e50-83e9-bed2-4094140a90f9` | **merged** (`83afbb818`, 143/143 stack green!) | audited (`6b26aef6-...`: semantics clean; H1/H2/M1/M2/L1 → Lane X) |
| **U — `elab-v2-ergo2`** | `k1/elab-v2-ergo2` (merged) | `elab-v2` + `k1-corpus`: impossible indexed `match` (`head`/`tail`), generalized recursive motives (linear `rev_acc`), pair `corec` seed | +282/−92 | `6b26af0a-c15c-83ea-a619-c709bcc670d1` | **merged** (`4e0398244`, 137/137 + clippy clean) | — |
| **V — `lean-typing-conv`** | `k1/lean-typing-conv` (merged) | `lean/k1/`: `K1.Typing` + `K1.Conv`, **50 public theorems, 0 sorry, 0 warnings** | +504/−12 | `6b26af1d-c694-83ea-bee1-fedd25f690dc` | **merged** (`ca89d3229`, `lake clean && lake build` green) | — |
| **W — `arena-check`** | `k1/arena-check` (merged) | `crates/k1-arena`: arena-native checker (**100k Def @ 10.36 ms / 7.2 MiB, 2,955× DAG eq!**) + diff tests | +980/−3 | `6b26af2e-dbc8-83ea-8671-718dea40e0c3` | **merged** (`2e7259acc`, 13/13 + clippy clean) | — |
| **X — `elab-v2-round4`** | `k1/elab-v2-round4` + M1 fixes (merged) | `crates/elab-v2`: fix round3 H1/H2/M1/L1 + `walk_flag` + iterative bare alias compression + indirect solved-head peeling (`3fd64843c`, `0979115e4`, `39967d989`, `79b5c1901`) | +167/−37 + M1 | `6b26b158-5874-83e8-bad9-916735cb70c9` | **merged** (`bec4200b6`..`79b5c1901`, 60/60 green!) | **SIGN OFF** (`review-elab-v2-m1-v4`) |
| **Y — `arena-nominal`** | `k1/arena-nominal` (merged) | `crates/k1-arena`: per-decl scratch reset + `IndBlock`/`CoIndDecl` + diff tests (**ElimNat 100k RSS −79.8%, drop ~44×**) | +1,626/−31 | `6b26b528-0cac-83ea-91c2-4dd1ad3d30cc` | **merged** (`9846dc149`, 33/33 + clippy clean) | audited (semantics clean; 5 hardening items → Lane AB) |
| **Z — `lean-model`** | `k1/lean-model` (merged) | `lean/k1/`: `K1/Sets.lean`, `K1/Model.lean` (bounded constant-free `ZFSet.{4}` consistency), `K1/Nominal.lean` (**94 public theorems, 0 sorry, 0 warnings**) | +1,626/−11 | `6b26b537-25ac-83ea-a65d-00a26bfe80c0` | **merged** (`260c6b4c6`, `lake clean && lake build` green) | — |
| **AA — `k1-tactics`** | `k1/tactics` (merged) | New `crates/k1-tactics`: zero-dep `#![forbid(unsafe_code)]` `refl`/`sym`/`trans`/`cong`/`rewrite_eq` + head-indexed `simp_eq` (gated by `k1::Env`) | 511 | `6b26b549-7bc4-83e9-a80a-e30bc76750e7` | **merged** (`3566846bc`, 4/4 + clippy clean) | — |
| **AB — `arena-fixes`** | `k1/arena-fixes` (merged) | `crates/k1-arena`: fix 5 audit items (external `ExprId` validation, linear metered levels, metered subst/shift, target saturation guard, checked `u32` capacity) | +675/−305 | — | **merged** (`ea4b4a3aa`, 40/40 + clippy clean; Defs 100k −32%, Nat 100k −37%) | audited (`review-arena-fixes`: 0 CRIT/HIGH; 2 MED + 1 LOW follow-ups) |
| **AC — `arena-wire`** | `k1/arena-wire` (merged) | Wire `k1-arena` into `k1-cli` (`replay --arena`), `k1-modules` (`verify_segment_arena`), `k1-bench` (real `.hthr` corpus: **1.45× / −31.1%** replay time!) | +506/−39 | — | **merged** (`a535ff711`, 58/58 + clippy clean) | — |
| **AD — `lean-checksound`** | `k1/lean-checksound` (merged) | `lean/k1/K1/CheckSound.lean`: executable checker + `infer_sound`/`convert_sound`/`check_sound` (**97/97 theorems, 0 sorry, only `[propext, Quot.sound]`**) | +309/−6 | — | **merged** (`c6f0ed336`, `lake clean && lake build` green) | — |
| **AE — `elab-tactics-seam`** | `k1/elab-tactics-seam` (merged) | `elab-v2` + `k1-tactics` + `k1-corpus`: `by { simp(...) }` zero-text, zero-thread seam (`swap`, `distrib_right`, `length_reverse_twice`; 0 parser edits!) | +229/−48 | — | **merged** (`4695aeeb2`, 89/89 + clippy clean) | — |
| **AF — `arena-polish`** | `k1/arena-polish` (merged) | `crates/k1-arena` + `k1/src/reduce.rs`: close `review-arena-fixes` + `same_atom` flat/interned parity (`9a28afd6f`); **flat beats interned 2.3×–6.5×** → flat default | +253/−82 + parity | — | **merged** (`26cd02376` + `9a28afd6f`, 46/46 + clippy clean) | audited (`review-arena-polish`: all safety/ID/fuel checks passed; depth/fuel parity fixed via `same_atom`) |
| **AG — `corpus-port`** | `k1/corpus-port` (merged) | `crates/k1-corpus`: real `lib/` ports (`ripple`, `registers`, `isort`: **471 LOC, 95 decls, 40 thms, 0 axioms**) + [FRICTION.md](../../crates/k1-corpus/FRICTION.md) | +627 | `6b26c05f-9114-83ea-abcd-4f6a69f6d0df` | **merged** (`e4f1eab64`, 11/11 + clippy clean) | — |
| **AH — `mathlib-bench`** | `k1/mathlib-bench` (merged) | `crates/k1-bench`: `--mathlib` 10k/100k diamond DAG, single-file elab, opaque edit, **diamond instances (2.71 s @ 2,560)** vs shared-head `simp` (4.07 ms!) | +292/−10 | — | **merged** (`a8261b0e5`, 3/3 + clippy + `--quick`/`--mathlib`/`--full`/`--million` green) | — |
| **AI — `lean-conv-sound`** | `k1/lean-conv-sound` (merged) | `lean/k1/K1/CheckSound.lean`: proof-producing `convertAt` + `convertAt_sound` (Sigma, Id, SEq, η, irrelevance, Nat/J/ElimNat/Empty; **98/98 thms, 0 sorry, only `[propext, Quot.sound]`**) | +233/−20 | — | **merged** (`ad699adaa`, `lake clean && lake build` green) | — |
| **AJ — `codegen-and-arena-design`** | `k1/codegen-and-arena-design` (merged) | New [elab-v2-arena-design.md](elab-v2-arena-design.md) (212 L) + [k1-codegen-spec.md](k1-codegen-spec.md) (204 L) | +416 | `6b26c21a-33ac-83e9-aa0a-1649450240e2` | **merged** (`a17705096`) | — |
| **AK — `elab-friction-and-trie`** | `k1/elab-friction-and-trie` (merged) | `crates/elab-v2`: retain local `let` defs, split recursive over-application, **instance discrimination trie (2,560 diamond: 877.9 → 1.56 ms, 564.3×!)** | +249/−53 | — | **merged** (`bf6fb1abd`, 77/77 + clippy clean) | audited (`review-ak-am`: 0 CRIT/HIGH; A1/A2 MED + A3 LOW pending) |
| **AL — `tactics-ergo`** | `k1/tactics-ergo` (merged) | `crates/k1-tactics`: `finite_cases`, `frame`, `expose`, `rewrite_exact` + `ProofError` (zero deps, `#![forbid(unsafe_code)]`) | +781/−16 | — | **merged** (`171b85054`, 10/10 + clippy clean) | — |
| **AM — `codegen-proto`** | `k1/codegen-proto` (merged) | New `crates/k1-codegen`: erasure + `K1-IR` + interpreter + C99 backend (`no_std`, no GC, GCC `-Werror` clean, **29/29 3-way oracle**) | 1,156 | — | **merged** (`9ed6f3467`, 9/9 + clippy clean) | **SIGN OFF** (`review-ak-am`, bounded prototype) |
| **AN — `lean-model-globals`** | `k1/lean-model-globals` (merged) | `lean/k1/`: `SigValid` + `Const`/δ soundness & consistency + **`streamSet` final coalgebra in `ZFSet.{4}`** (**102/102 thms, 0 sorry, 0 warnings**) | +351/−68 | — | **merged** (`83a9342a9`, `lake clean && lake build` green) | — |
| **AO — `elab-tactics-wire`** | `k1/elab-tactics-wire` (merged) | Wire `finite_cases`/`frame`/`expose`/`rewrite_exact` into `by { ... }`; corpus **471 → 415 LOC (−56)** (`ripple` −25%, `get` deleted!) | +259/−143 | — | **merged** (`135fad382`, 88/88 + clippy clean) | — |
| **AP — `syntax-hints`** | `k1/syntax-hints` (merged) | `crates/syntax-v2`: 10 zero-backtracking `FRICTION.md` §1 hints (0 API breaks, 10k fuzz, 0 throughput regression) | +124/−4 | — | **merged** (`507171ebb`, 17/17 + clippy clean) | — |
| **AQ — `codegen-slice2`** | `k1/codegen-slice2` (merged) | `crates/k1-codegen`: `CoIndDecl` thunks/vtables, **52 freestanding `-ffreestanding -c -Werror` `.o`s** (`T k1_run` only), `ripple`/`isort` proof erasure (**49/49 oracle**) | +557/−18 | — | **merged** (`18b7676d7`, 13/13 + clippy clean) | — |
| **AR — `bench-clean-and-store`** | `k1/bench-clean-and-store` (merged) | Direct `k1-tactics` dep (0 warnings), new safe `K1DB` store (**100k open 3.78 ms, 36.1× lazy speedup!**), 100k elab profile (**76.1% elab / 22.3% parse**) | +384/−24 | — | **merged** (`74ff0db13`, 5/5 + clippy clean) | audited (`review-ao-aq-ar`: safe/zero-dep/lazy checksums pass; malformed fuzz TBD) |
| **AS — `surface-ergo-v2`** | `k1/surface-ergo-v2` (merged) | Fix `review-ak-am` A1/A2 + `with (...)`, nested patterns + wildcard, `match generalizing (...)`, `struct` projections | +602/−153 | — | **merged** (`c505d1e36`, 100/100 + clippy clean) | audited (`review-as-ax`: 0 CRIT/HIGH; 1 MED indexed nested `_` + 1 LOW retry err) |
| **AX — `arena-opt`** | `k1/arena-opt` (merged) | `crates/k1-arena`: **100k `--mathlib` replay 491.7 → 222.8 ms (−54.7%, 2.43× vs `k1`!)**, **synthetic 11.27M decls/s**, **interdep 550k decls/s** | +341/−75 | — | **merged** (`4a48c9571`, 49/49 + clippy clean) | **SIGN OFF** (`review-as-ax`, 0 findings) |
| **AY — `k0-cross-check`** | `k1/k0-cross-check` (merged) | New `crates/k1-k0-check` (`K0` untouched!): **46/46 `K0↔K1↔K1-arena` agreement** + 1 pinned `Empty` delta | 476 | — | **merged** (`0dc6b7a97`, 43/43 + `--no-deps` clippy clean) | — |
| **AZ — `tactics-solvers`** | `k1/tactics-solvers` (merged) | `crates/k1-tactics`: `chain_eq`, `nat_ring` + `NatLemmas`, `congr_args` (zero deps, `#![forbid(unsafe_code)]`) | +753 | — | **merged** (`4914955ca`, 13/13 + clippy clean) | — |
| **BA — `depth-and-conv`** | `k1/depth-and-conv` (merged) | `k1` + `k1-arena`: iterative WHNF worklist (4,096 elims) + iterative `Succ` conv (**debug `deque` 1,027 → 146 ms, 7.0×!**; `encode`/`count` @ 63/127/255, `roundTrip(255)`) | +360/−220 | — | **merged** (`66da08ef0`, 157/157 + clippy clean) | — |
| **BB — `wire-solvers-and-refactor`** | `k1/wire-solvers-and-refactor` (merged) | Wire `chain_eq`/`congr_args`/`nat_ring` into `by { ... }` + refactor corpus (**1,284 → 1,253 LOC, −31** + `nat_ring` product-of-sums!) | +400/−280 | — | **merged** (`a2082f268`, 103/103 + clippy clean) | — |
| **BC — `store-fuzz`** | `k1/store-fuzz` (merged) | `crates/k1-store`: **133,276 malformed cases + 1,024 round-trips (0.09 s, 0 panics!)**, hardened row indexing & fallible alloc | +280/−4 | — | **merged** (`2289654eb`, 6/6 + clippy clean) | — |
| **BD — `codegen-real-corpus`** | `k1/codegen-real-corpus` (merged) | `crates/k1-codegen`: real elaborated `.hthr` corpus → C99 + **standalone `-nostdlib -static` ELF (`nm -u` empty, exit 0)**, ASan+UBSan **21/21** | +392/−189 | — | **merged** (`d03623d41`, 21/21 + clippy clean) | — |
| **BE — `lean-subst-and-wtype`** | `k1/lean-subst-and-wtype` (merged) | `lean/k1/`: **`W`-type initial algebra** (`w_sup`, `wSet_mem_ULevel`, `w_initial`) + **syntactic `substLevel` preservation** (**115/115 thms, 0 sorry, 0 warnings**) | +422/−6 | — | **merged** (`4763197a0`, `lake clean && lake build` green) | — |
| **BF — `elab-arena-spike`** | `k1/elab-arena-spike` (merged) | New `crates/elab-v2-arena` (628 prod LOC; solver **249 vs 990 LOC**!): **10k 2.39× (75.7 vs 181.0 ms), 100k 2.34× (773.5 vs 1,813.2 ms)**, 110k decls exact match! | 938 | — | **merged** (`33834769e`, 7/7 + clippy clean) | audited (`review-ba-bb-bf`: 1 MED occurs-check + 1 LOW flex-flex) |
| **BG — `elab-v2-polish`** | `k1/elab-v2-polish` (merged) | `crates/elab-v2`: close A1 (`Wrap(Nil)/Wrap(_)`), A2 (retry diag), iterative WHNF/`Succ` — **source `binary` `Refl()` @ 63/127/255 pass!** | +161/−68 | — | **merged** (`ad4dc8898`, 94/94 + clippy clean) | — |
| **BH — `elab-arena-stage1`** | `k1/elab-arena-stage1` (merged) | `crates/elab-v2-arena`: direct `k1-arena` backend (**100k RSS 428.5 → 302.3 MiB, −29.4%**, 1.86× vs legacy!), `let`, `IndBlock`/`struct`/`match`, flat instance trie (**289k q/s**), 20k shared-prefix tests | +1,222/−169 | — | **merged** (`7cb41a557`, 17/17 + clippy clean) | — |
| **BI — `modules-arena-direct`** | `k1/modules-arena-direct` (merged) | `Build::verify_project_arena`: **100k Cold 177.8 → 76.9 ms (2.31×, 1.30M decls/s)**, **Warm 2.33×**, **Opaque 2.26×**, 10k **1.35M decls/s**! | +259/−55 | — | **merged** (`536cbcb72`, 14/14 + clippy clean) | — |
| **BJ — `lean-gpd-or-globals`** | `k1/lean-gpd-or-globals` (merged) | `lean/k1/K1/Gpd.lean`: **`BZ₂` groupoid model (`no_K`, `no_UIP`, `no_strict_transport`, `J_refl`, `J_loop`, `seq_irrel`) — 0 axioms!** (**123/123 thms, 0 sorry, 0 warnings**) | +195/−5 | — | **merged** (`fad4da0b3`, `lake clean && lake build` green) | — |
| **BK — `syntax-beauty`** | `k1/syntax-beauty` (merged) | `syntax-v2` + `elab-v2`: `namespace Foo { ... }`, `fn f<A>(x: A) -> A`, `{a, b: Nat}`, `=`/`:=`/`theorem { ... }`, brace-less `by rw`/`simp`/`omega`, **Option C `List<Nat>` (50k +1.7% vs Option B, no cliff)** | +544 net | — | **merged** (`93ef6917e`, 116/116 + corpus 15/15 + clippy clean) | ready for fresh audit |
| **BL — `omega`** | `k1/omega` (merged) | New `crates/k1-omega`: zero-dep zero-axiom Fourier–Motzkin/Farkas linear `Nat` solver emitting `k1::Env::add`-checked proofs (**71 µs/prob solve+emit, 3.49 ms check**) | 1,519 | — | **merged** (`d760158d1`, 45+1 pass, clippy clean) | ready for fresh audit |
| **BM — `tactics-rw`** | `k1/tactics-rw` (merged) | `crates/k1-tactics`: `Simp::rw` + `RwStep { proof, reverse, occ }`, `unfold_eq`, `ext_sigma`, `ext_pi` (+ `elab-v2/src/term.rs` `ProofError::Rewrite` arm) | +570/−3 | — | **merged** (`6dbf7ea52`, 19/19 + clippy clean) | — |
| **BN — `elab-arena-stage2`** | `k1/elab-arena-stage2` (merged) | `crates/elab-v2-arena`: fix `review-ba-bb-bf` Part C (occurs-check, flex-flex, rollback) + universe metas, deferred constraints, indexed `Vec`, `CoIndDecl` (**100k 934.1 ms / 289.4 MiB**) | +1,015/−124 | — | **merged** (`7a31cd33d`, 26/26 + clippy clean) | ready for fresh audit |
| **BO — `migrate-proto`** | `k1/migrate-proto` (merged) | `scripts/k1-migrate.py` + [k1-migration-report.md](k1-migration-report.md): 1,816-file scan (**591 / 32.5% clean**, `lib/c0` **64.9%**, top blockers `omega`/`rewrite`/`def`/`mut`/`instance`/bind, Wave 1 50 `lib/std`) | +422 | — | **merged** (`f8f2152b9`, self-test passed) | — |
| **BP — `lean-gpd-families`** | `k1/lean-gpd-families` (merged) | `lean/k1/K1/Gpd.lean`: `GpdFam`, strict indexed category (9 `rfl` laws), dependent `J`/`J_refl`, `BZ₂.swap`/`gpd_J_loop`/`gpd_no_K`/`gpd_no_UIP`, `GpdFam.pi` (**137/137 thms, 0 sorry, 0 warnings**) | +350/−7 | — | **merged** (`8f3be5378`, `lake clean && lake build` green) | — |
| **BQ — `review-bk-bl-bn`** | read-only | Fresh independent audit of BK (`syntax-beauty`), BL (`omega`), BN (`elab-arena-stage2`) on `c2b4a473b` (0 critical kernel bypasses) | read-only | — | **done** (A1–A6, B1–B3, C1–C4 logged; A2/A3/A4/A6/B3/C1–C4 closed in BR/BT/BW/BX) | — |
| **BR — `wire-omega-rw`** | `k1/wire-omega-rw` (merged) | `crates/elab-v2/`: wire `by omega` (lazy reuse, atomic), `by rw(p, -q)` + occ targeting, `unfold_eq`/`ext_sigma`/`ext_pi` (+ BT `record.rs` & `parity` test seam) | +420/−13 | — | **merged** (`0bb8d8872`, 87/87 + clippy clean) | A1/A5 queued |
| **BS — `arena-rewind`** | `k1/arena-rewind` (merged) | `crates/k1-arena/`: O(1) `checkpoint()`/`rewind(cp)`/`add_checked` (**59 ns flat / 133 ns interned** @ 100k decls!) | +301/−11 | — | **merged** (`cc685dbc1`, 55/55 + diff 8/8 + clippy clean) | ready to wire into `elab-v2-arena` |
| **BT — `omega-int`** | `k1/omega-int` (merged) | `crates/k1-omega/`: GCD/divisibility/parity integer cuts + compact `NatLit` certs past 10k (**100-prob bench −27% solve+emit, −54% check**) | +477/−165 | — | **merged** (`38fea7a02`, 60+1 pass, clippy clean) | B1/B2 + `install_with_decls` queued |
| **BU — `migrate-wave1`** | `k1/migrate-wave1` (merged) | `scripts/k1-migrate.py --check` + [k1-migration-report.md](k1-migration-report.md) + **7 real `lib/std` Wave 1 modules (592 LOC, 99 decls, 62 thms, 0 axioms)** passing real K1! | +850/−19 | — | **merged** (`2798f6ea8`, 22/22 corpus + self-test + clippy clean) | — |
| **BV — `lean-gpd-ctx`** | `k1/lean-gpd-ctx` (merged) | `lean/k1/K1/Gpd.lean`: comprehension (`ext`/`pair`/`diag`/`weaken`), dependent `Sigma`/`Pi`, varying-context `Id`/`depJ`/`depJ_subst`, `BZ₂.ctx_J_loop`/`ctx_no_K`/`ctx_no_UIP` (**161/161 thms, 0 sorry, 0 warnings, 0 project axioms**) | +1,333/−10 | — | **merged** (`c3dece5c1`, `lake clean && lake build` green) | — |
| **BW — `elab-arena-audit-fixes`** | `k1/elab-arena-audit-fixes` (merged) | `crates/elab-v2-arena/`: fix **C1** (`==` carrier sort), **C2** (defer same-head flex-flex), **C3** (self-bounds/zero-max/cycles), **C4** (metered gen-cached levels) | +304/−63 | — | **merged** (`04c82b96a`, 32/32 + 10k/100k diff + clippy clean) | ready for sign-off |
| **BX — `syntax-audit-fixes`** | `k1/syntax-audit-fixes` (merged) | `crates/syntax-v2/`: fix **A3** (Option C prefix ops; kept `|h: And<P, Q>|` & `f(a<b, c>(d))` for real `logic.hthr`), **A4** (brace-balanced ns recovery), **A6** (compound `=` RHS) | +204/−28 | — | **merged** (`6d533682a`, 22/22 + fuzz 4/4 + clippy clean) | Option C settled by user |
| **BY — `elab-v2-audit-fixes`** | `k1/elab-v2-audit-fixes` (merged) | `crates/elab-v2/`: fix **A1 (HIGH)** (temporary rigid header universes during tactic dispatch) & **A5 (MEDIUM)** (reject `T::C` constructor alias collisions in both orders) | +84/−33 | — | **merged** (`a3a2b5a2f`, 90/90 + clippy clean) | — |
| **BZ — `omega-audit-fixes`** | `k1/omega-audit-fixes` (merged) | `crates/k1-omega/`: fix **B1** (immutable provenance-checked `NatArithLemmas` + `install_with_decls`; **deleted `elab-v2/src/record.rs`!**) & **B2** (linear/cut refutation before diseq splitting + 256-node budget) | +195/−41 | — | **merged** (`19cf88573`, 63+2 pass, +0.4% bench, clippy clean) | — |
| **CA — `elab-arena-rewind`** | `k1/elab-arena-rewind` (merged) | `crates/elab-v2-arena/`: deleted prefix-replay journal, wired `k1-arena` O(1) rewind (**10k rollback 46.09 ms → 1.17 µs, 39,324×; 100k 567.11 ms → 1.16 µs, 488,051×; normal 100k −8.6%**) | +107/−106 | — | **merged** (`e62c4930f`, 34/34 + 10k/100k diff + clippy clean) | — |
| **CB — `syntax-wave1-gaps`** | `k1/syntax-wave1-gaps` (merged) | `crates/syntax-v2/`: dependent arrows, inferred lambdas, list literals, unicode `¬`, targeted default diag (**Wave 1 `heather-k1 parse` `4/20 → 13/20`!**, 0 new AST variants, `wave1::logic` green) | +206/−27 | — | **merged** (`2897f4976`, 46 pass + fuzz 4/4 + clippy clean) | — |
| **CC — `lean-gpd-univ`** | `k1/lean-gpd-univ` (merged) | `lean/k1/K1/Gpd.lean`: groupoid universe `U : Groupoid.{1}`, `El`, `classify`, definitional `Sigma`/`Pi`/`Id`/`Empty`/`Triv`/`Nat`/`BZ₂`, `swap_ne_id`, `depJ_loop`/`no_K`/`no_UIP` (**175/175 thms, 0 sorry, 0 warnings, 0 project axioms, 0 `Classical.choice` in 60 gpd thms**) | +228/−29 | — | **merged** (`66b896d61`, `lake clean && lake build` green) | — |
| **CD — `review-br-bs-bt-bw`** | read-only | Fresh audit on `d8082b1b0`: **B (`arena-rewind`) SIGN OFF**, **C (`omega-int`) SIGN OFF**, A (`omega` match-branch beta + `unfold_eq` residual), D (`carrier_level` beta + shifted zero-max) | read-only | — | **done** (0 kernel unsoundness, 0 arena corruption) | — |
| **CE — `elab-v2-cd-fixes`** | `k1/elab-v2-cd-fixes` (merged) | `crates/elab-v2/`: close **CD Part A1** (metered goal/hyp reduction before `omega` preserving arith heads) & **A2** (`unfold_eq` residual endpoint + tactic span) | +77/−13 | — | **merged** (`cfabcf149`, 94/94 + clippy clean) | — |
| **CF — `elab-arena-stage3`** | `k1/elab-arena-stage3` (merged) | `crates/elab-v2-arena/`: close **CD Part D1** (`carrier_level` beta) & **D2** (shifted zero-max) + **general delta/beta/iota conv, mutual `IndBlock`, nested patterns** (**10k −5.3%, 100k RSS 293.9 MiB, rollback 1.12 µs**) | +708/−232 | — | **merged** (`482006945`, 43/43 + 10k/100k diff + clippy clean) | ready for fresh audit |
| **CG — `syntax-wave1-part2`** | `k1/syntax-wave1-part2` (merged) | `crates/syntax-v2/`: **Wave 1 real `heather-k1 parse` `13/20 → 20/20` (100%!)** + 20/20 fmt/reparse (`0x`/`0b`/`0o`, `++`, `[C; k]`, `⟨a, b⟩`, `Frame { x: v }`, `apply/give`, `⊢`, `≈`, `Ast::defaults`, 128-tok Option C) | +237/−42 | — | **merged** (`ad680e3c4`, 49+1 pass + fuzz 4/4 + clippy clean) | — |
| **CH — `migrate-wave2`** | `k1/migrate-wave2` (merged) | `scripts/k1-migrate.py` + `k1-migration-report.md` + `crates/k1-corpus/wave2/`: **20 real `lib/std` modules combined (1,439 LOC, 263 decls, 130 thms, 0 axioms, 0 `sorry`)** — 21 `by omega`, 5 `by rw(...)`! | +1,048/−4 | — | **merged** (`3c9e12dc6`, 23/23 corpus + self-test + 1,816-file idemp + clippy clean) | — |
| **CI — `lean-gpd-syntax`** | `k1/lean-gpd-syntax` (merged) | `lean/k1/`: 2-level cumulative groupoid universe hierarchy, `GpdBase` (`Empty`/`Unit`/`Nat` elims + beta/subst), `GpdInterp` (**`k_type`/`no_k_section`, `uip_type`/`no_uip_section`!**; **208/208 thms, 0 sorry, 0 warnings, 0 project axioms, 0 `Classical.choice` in 93 gpd thms**) | +772/−27 | — | **merged** (`0f5122979`, `lake clean && lake build` green) | — |
| **CJ — `codegen-wave1`** | `k1/codegen-wave1` (merged) | `crates/k1-codegen/`: **all 7 Wave 1 `lib/std` modules** pass **24/24** 3-way parity, **24/24** freestanding `-Werror` `.o`s, **24/24** ASan+UBSan, **13/13** static ELFs + fix `certified_lookup` type-family specialization | +171/−1 | — | **merged** (`3e37a50e8`, 28/28 + clippy clean) | — |
| **CK — `cli-multi-file`** | `k1/cli-multi-file` (merged) | `crates/k1-modules` + `k1-cli`: real `import` resolution, diamond DAG, cycle chains, `check --root`, K1DB opaque cutoff (**100f Warm 38.7 ms / Opaque 45.6 ms; 500f Warm 213.4 ms / Opaque 292.8 ms, 1 rebuilt**) | +535/−37 | — | **merged** (`7baf3877d`, 25/25 + clippy clean) | — |
| **CL — `elab-v2-wave2-ergo`** | `k1/elab-v2-wave2-ergo` (merged) | `crates/elab-v2/`: `0x`/`0b`/`0o` literals, `Ast::defaults`, inferred lambdas + dep match propagation, scoped generated heads (`binary` `wellFounded` w/o `@Intro`; **10k 25.2 ms / 396.7k decls/s**) | +346/−26 | — | **merged** (`9b628b228`, 104/104 + clippy clean) | CP A1/A2 queued |
| **CM — `elab-arena-stage4`** | `k1/elab-arena-stage4` (merged) | `crates/elab-v2-arena/`: dependent `match` motives, fallthrough `_` wildcards, projection-triggered coinductive conv (**100k 1,270.3 ms / 300.9 MiB / 1.11 µs rollback — 1.81× faster & −31.1% RSS vs `elab-v2`!**) | +780/−195 | — | **merged** (`697401e50`, 49/49 + 10k/100k diff + clippy clean) | CP B1–B5 queued |
| **CN — `codegen-wave2`** | `k1/codegen-wave2` (merged) | `crates/k1-codegen/`: **13/13 Wave 2 `lib/std` modules** pass 3-way parity, freestanding `-Werror` `.o`s, 14/14 ASan+UBSan, static ELFs (**GCC `-O2` vs `k1` eval: `tree` 931×, `certified_lookup` 232×, `parser` 179×, `list` 149×, `nat` 96×!**) | +507/−4 | — | **merged** (`d64a1c0e1`, 42/42 + sanitizers + clippy clean) | — |
| **CO — `lean-gpd-sound`** | `k1/lean-gpd-sound` (merged) | `lean/k1/K1/GpdInterp.lean`: subst under binders, conversion (`beta`/`eta`), syntactic `J`/`Nat`/`Empty` soundness, **`no_k_deriv` & `no_uip_deriv` (0 semantic premises!)** (**233/233 thms, 0 sorry, 0 warnings, 0 project axioms, 0 `Classical.choice` in 118 gpd thms**) | +1,131/−40 | — | **merged** (`44454e4e5`, `lake clean && lake build` green) | — |
| **CP — `review-ce-cf-cg`** | read-only | Fresh audit on `6b6f712c0`: 0 kernel soundness bypasses; logged A1–A2 (`omega` reduced-dom deps/scrutinee), B1–B5 (mutual shadowing **HIGH**, `assign` whnf, Nat fast-path, quad inversion), C1–C4 (record/vec/Option C) | read-only | — | **done** (closed by CL + CQ–CS) | — |
| **CQ — `elab-v2-cp-fixes`** | `k1/elab-v2-cp-fixes` (merged) | `crates/elab-v2/`: close **CP A1** (reduced-telescope `omega` dep closure) & **A2** (explicit arith protection inside stuck eliminators) | +127/−27 | — | **merged** (`4cd7b70d1`, 108/108 + clippy clean) | CV `0x0` queued |
| **CR — `elab-arena-cp-fixes`** | `k1/elab-arena-cp-fixes` (merged) | `crates/elab-v2-arena/`: close **CP B1–B5 + C4** (mutual shadowing **HIGH**, `assign` `whnf`, Nat fast-path/order, hash-map spine inversion, radix `Nat`) + **mutual `IndBlock` 1.73×–2.47×, Single 100k 1.93×** | +195/−48 | — | **merged** (`4f9e72645`, 57/57 + 10k/100k diff + clippy clean) | CV binder/defaults queued |
| **CS — `syntax-cp-fixes`** | `k1/syntax-cp-fixes` (merged) | `crates/syntax-v2/`: close **CP C1–C3** (`theorem t: T = Frame { x: v };`, `[T; n]` semicolon, `≈`/`++`/`⟨⟩` in Option C scanner) | +55/−14 | — | **merged** (`fd4eb8c72`, 52+1 pass + clippy clean) | — |
| **CT — `k1-bench-unified`** | `k1/k1-bench-unified` (merged) | `crates/k1-bench/`: `--unified` 16-row isolated-process suite (**11.75 s**: `k1-arena` 100k **4.63M decls/s**, `elab-v2-arena` 100k **1.07M decls/s / 3.07× vs `elab-v2`**, `syntax-v2` Wave 1+2 **32.0 MB/s**, `k1-modules` 100f opaque **38.4 ms**) | +437/−9 | — | **merged** (`014acf5ff`, 4/4 + `--quick` + `--unified` + clippy clean) | — |
| **CU — `lean-gpd-full`** | `k1/lean-gpd-full` (merged) | `lean/k1/`: `Core.Full` unified dep `Π`/`Σ`/`Id`/elim interp, `Full.convert`/`move_coherent`, unconditional `specialize_k`/`specialize_uip`, `exclude_k`/`exclude_uip` (**244/244 thms, 0 sorry, 0 warnings, 0 project axioms, 0 `Classical.choice` in 128 gpd thms**) | +728/−180 | — | **merged** (`e3b49c36f`, `lake clean && lake build` green) | — |
| **CV — `review-ck-cl-cm-cn`** | read-only | Fresh audit on `b59efe0ce`: **D (`codegen-wave2`) SIGN OFF**; logged A (K1DB defaults fingerprint **HIGH**, hard-link `--wire-out`), B (`0x0` vs `Flag::Zero`), C (module-wide ctor set, ignored `Ast::defaults`) | read-only | — | **done** (closed by CW–CY!) | — |
| **CW — `modules-cv-fixes`** | `k1/modules-cv-fixes` (merged) | `crates/k1-modules` + `k1-cli`: close **CV Part A** (defaults in K1DB interface fingerprint + cache version bump; Unix `dev`+`ino` hard-link guard + atomic temp rename for `--wire-out`) | +132/−14 | — | **merged** (`7e240db2b`, 28/28 + clippy clean) | — |
| **CX — `elab-v2-cv-fix`** | `k1/elab-v2-cv-fix` (merged) | `crates/elab-v2/`: close **CV Part B** (numeric `0`/`0x0` patterns require normalized `Nat` carrier at top-level & nested fields) | +51/−0 | — | **merged** (`c603153d5`, 111/111 + clippy clean) | DB `Add(1,0)`/64-probe queued |
| **CY — `elab-arena-cv-fixes`** | `k1/elab-arena-cv-fixes` (merged) | `crates/elab-v2-arena/`: close **CV Part C** (carrier-sensitive nested binders + reject `Ast::defaults`) + **nested match −21.3%** (**100k `633.5 ms` vs `elab-v2` `2,253.6 ms` = `3.56×`**, rollback `832 ns`, mutual `109.9 ms`) | +124/−31 | — | **merged** (`137651e61`, 61/61 + 10k/100k diff + clippy clean) | — |
| **CZ — `migrate-wave3`** | `k1/migrate-wave3` (merged) | `scripts/k1-migrate.py --root` + `k1-migration-report.md` + **`crates/k1-corpus/wave3/`**: **16 connected multi-file `lib/std` modules (`828 LOC`, `164 decls`, `62 thms`, 0 axioms, 0 `sorry`)** w/ diamond `entry → {store_graph, certified_lookup} → list`! | +1,043/−1 | — | **merged** (`458a15638`, 24/24 corpus + CLI + wire replay + clippy clean) | — |
| **DA — `lean-gpd-close`** | `k1/lean-gpd-close` (merged) | `lean/k1/`: `Full.weaken`/`Full.subst`, `Change.subst`/`move_reindex`, `Full.recover_var`, **unconditional `no_k_full`/`no_uip_full`/`no_k_function`/`no_uip_function`** (**260/260 thms, 0 sorry, 0 warnings, 0 project axioms, 0 `Classical.choice` in 144 gpd thms**) | +953/−87 | — | **merged** (`d67c42dc4`, `lake clean && lake build` green) | — |
| **DB — `review-cq-cr-cs`** | read-only | Fresh audit on `955bf1120`: **B (`elab-arena-cp-fixes`) SIGN OFF**; logged A (`Add(1,0)` residual `ElimNat`, 64-probe counter) & C (nested `:=` needs `depth == 0`, `>` inside `⟨…⟩`) | read-only | — | **done** | — |

*(Do **not** launch `K1-fast` until Lanes A + B + C check the thin-slice corpus in `elab-v2-spec.md` §5 and give us real profiling numbers.)*

---

## 3. Ready-to-Use Worker Briefs

Keep briefs collaborative and clear — share the big picture and trust workers to make smart adjacent tweaks, while flagging the few real invariants that matter (equal-or-lower formal strength, non-master branch, clean diffs, fresh review).

### Lane A Brief — `K1-ref` (`k1/ref`)
```text
Work on a new non-master branch `k1/ref` and push it to origin when ready (never push to master).
Goal: Implement `K1-ref`, a minimalist, fast, layer-free Russell MLTT kernel in a new sibling crate `crates/k1`, following `docs/kernel/k1-spec.md` and `docs/kernel/minimal-core-redesign.md` (and borrowing clean patterns from `crates/core-kernel`, while leaving `crates/core-kernel` and `crates/kernel` untouched).

Why we're doing this: We want Heather's core to stay minimalist in formal strength (predicative, no K/UIP, no IR/II, no impredicative Prop, no coinductive eta, no guardedness checker) while eliminating anonymous Sum/Wf/IWf/W lowering bloat and scaling cleanly toward mathlib x 100 (millions of decls via O(1) absolute `Const(u32)` lookup, parallel-friendly immutable `&Env`, and arena/flat-ID-friendly representations ready for an eventual Heather-in-Heather rewrite).

Key pieces:
- `#![forbid(unsafe_code)]`, zero runtime deps, zero accelerators (`K1-ref` is the simple reference checker).
- Tiny canonical max-of-offsets `LevelExpr` (test the exact floor/subsumption edge cases!).
- `IndBlock` (single unified form for ordinary and mutual indexed strictly-positive inductives, no K, no nested inductives in v1) and `CoIndDecl` (negative multi-field coinductive records, `Corec` + `Proj`, beta only under `Proj`, no eta).
- Prefer registering `Ind`/`Ctor`/`Rec`/`CoInd`/`Proj`/`Corec` through uniform `Const` heads so conversion/subst/indexing stay simple.
- Include unit tests and mandatory negative soundness controls (K/UIP rejected, non-positive Ind/CoInd rejected, universe violation rejected, open `corec` terminates, `SEq` has no `transp`, fuel exhaustion never admits a decl).
- Wire `crates/k1` cleanly into the workspace (don't disturb existing crates' builds/tests). Run `scripts/test -p heather-k1` (or `cargo test -p heather-k1` under `ulimit` per `CLAUDE.md`).

Keep it small and readable (aim around <=4–5k LOC including tests). You have room to simplify any rule in `k1-spec.md` that feels awkward — just document any deviation and why in your final summary!
In your final message report: branch name + commit SHA, file-by-file LOC breakdown, tests run and results, any spec tweaks/ambiguities you resolved, and the next useful step for Lane C (`elab-v2`).
```

### Lane B Brief — `syntax-v2` (`k1/syntax-v2`)
```text
Work on a new non-master branch `k1/syntax-v2` and push it to origin when ready (never push to master).
Goal: Implement `crates/syntax-v2`, a clean, Zig-like, line/decl-independent LL(1) + Pratt parser and flat arena-based typed AST following `docs/kernel/syntax-v2-spec.md` and `docs/kernel/minimal-core-redesign.md`. Leave `crates/syntax` and `crates/elab` untouched.

Why we're doing this: Today's `crates/syntax` is 20.8k LOC with packrat backtracking, whitespace-sensitive `<`/`>>`, forward scans (`on_names_ahead`), 41 `\0` sentinel strings, and embedded lowering. We want a dead-simple, linear-time frontend that parses declarations independently (great for mathlib x 100 parallel parsing and error recovery) and exposes a clean `parse_file` / `parse_decl` boundary so a future Heather-in-Heather rewrite can plug in verified fancy parsing techniques without changing the elaborator.

Key pieces:
- Explicit disambiguated generic/universe syntax (zero `<`/`>` backtracking, zero packrat memo, zero `tight()` whitespace rules, lexer treats `>>` as two `>` tokens).
- Unified `Expr` grammar for both types and terms with one small Pratt precedence table.
- Real typed AST nodes in flat `Vec`s indexed by `u32` IDs (`SymId`, `ExprId`, `DeclId`) with byte spans and string interning. Zero `\0` sentinel strings, zero embedded imperative/CPS/loop-measure lowering.
- Clean decl-level error recovery (sync to next top-level keyword so one bad decl doesn't poison the rest).
- Tests covering deeply nested expressions/types (linear-time sanity), error recovery, valid spans, and a small parse-throughput smoke test.

Keep it compact and joyful to read (aim around <=2.5k LOC including tests). If a surface syntax detail in `syntax-v2-spec.md` feels awkward or ambiguous, pick the cleanest unambiguous option and note it in your summary.
In your final message report: branch name + commit SHA, file-by-file LOC breakdown, exact grammar summary, tests run and results, and any syntax tweaks for Lane C (`elab-v2`).
```

### Fresh Reviewer Brief (Template)
```text
You are a fresh, independent reviewer auditing branch `<branch>` against `docs/kernel/minimal-core-redesign.md` and `<spec-doc>`. Do not modify code unless asked; review critically and honestly (no cheerleading).

Check specifically:
1. Formal strength & soundness (any K/UIP leak, positivity bug, universe/floor bug, `Corec` unfolding without `Proj`, `SEq` `transp`, fuel-skip soundness).
2. Simplicity & accidental complexity (are we sneaking back toward old Heather's encodings, backtracking, cloning, `\0` sentinels, or unnecessary abstraction layers?).
3. Mathlib x 100 scaling (any O(n^2) loops, shifting globals, linear scans over decls/instances, deep cloning, or unbounded allocations?).
4. Heather-in-Heather readiness (are the core data structures clean, flat, and swappable?).
5. Missing tests, concrete bugs (with file:line), and the top 3 simplifications worth making before merging.
```
