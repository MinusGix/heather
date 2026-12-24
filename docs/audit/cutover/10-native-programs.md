# Area 10: Native Programs

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 228 / 228 files (`41,100` lines, 0 unread)
- **Opponent pass:** 10 findings challenged (`N-01..N-10`); **0 removed**, **3 reclassified** (`N-06`: A/C → A/B/C/E; `N-07`: E → A with C note; `N-09`: A/B/C → A/B/C/E/F), **7 confirmed** with exact line and algorithm-status precision.

---

## Findings

### N-01 — Direct verified x86-64 compilation from user `.hthr` source (`compile-x86`, `compile-owned`) not yet available from CLI
- **Class:** B (deliberate replacement staged in `docs/native/compiler-design.md:40-43,1174-1185`) + C (current `heather build` C99 stopgap is unverified and narrow; `lib/native/` has no CLI or `.o` writer yet) + F (active branches `origin/claude/machine-code`, `origin/claude/optimizer`, `origin/claude/ownership-design`)
- **Area:** 10 (Native programs)
- **What you could do before:** `crates/cli/src/native.rs` (2,647L), `native/verified*.rs` (3,447L), and `compile-owned` compiled user-written `runtime fn` / `owned fn` to System V x86-64 `.s`/`.o` with zero-axiom certificates (`_returns`, `_sysv_entry`, `EndToEnd`), supporting `u8`/`u16`/`u32`/`u64`, `&[T]`/`&mut [T]`, records, flat enums, stack arrays, 8+ args, 2–9 word returns, calls, recursion, nested loops, and erased proof params.
- **What happens today:**
  - `heather build <file> --export <fn> --obj out.o` (`crates/k1-cli/src/build.rs:103-107,163-184`, `crates/k1-codegen/src/c99/exports.rs:88-93,246-248`) emits **unverified C99** via `cc`/`gcc`, accepts only `Nat`, `Bool`, `List<Nat>`, refuses `*` and most `decreases`, and uses a fixed 4096-slot stack arena that traps with `SIGILL` on modest recursion (`triangle(80)`, `issues/c-backend-multiplication-and-memory.md:14-27`).
  - `lib/native/` (46 files, 11,296L) compiles **57 of 69** small routines (`docs/native/compiler-design.md:822-824`), with 7 proved by `Refl()` in `lib/native/examples/machine.hthr:14-28` (`sum`, `memchr`, `memcmp`, `memcpy`, 3 divisions) and `sum_right` at line 38 — but has **no CLI command**, **no `.o`/ELF output** (`compiler-design.md:1061`), and refuses calls, bit-counts, constant tables (`crc32`), and double-loop updates (`sort`).
  - **Class F coverage:** `origin/claude/machine-code` (+5 commits: `Target::usual`, multi-outcome `Flow`, caller frame room, settled answers #8–#13; no calls/tables/`.o`/CLI yet); `origin/claude/optimizer` (+3 commits, +2,235L e-graph core; not wired to `compile`); `origin/claude/ownership-design` (+3 commits, +2,103L `owning.hthr` sketch; not wired to `lib/native`).
  - Searches: (1) `git grep -E 'compile-x86|write-elf|compile-owned' -- crates lib` → 0 hits; (2) `git grep -E 'compile_native|lib/native' -- crates/k1-cli/src/` → 0 hits; (3) direct read of `build.rs:103-107`, `exports.rs:247`, `machine.hthr:14-38`.
- **Who used it:** Every native systems user (`examples/{binary-search,sort,utf8,owned-native,x86-native}`).
- **Why it matters:** Users cannot compile their own Heather functions to certified x86-64 machine code from the CLI yet.
- **How to get it back:** Complete Parts B–E of `docs/native/compiler-design.md` and wire `lib/native/` into `heather build` (size: large, actively in progress).
- **How sure:** Certain.

### N-02 — Standalone static Linux ELF executables & I/O tools (`write-elf`, `compile-owned --elf`) deferred to Part G
- **Class:** B (`docs/native/compiler-design.md:1084-1085,1184`: Part G *"Programs (§11, §14): the world, capabilities, start-up | `wc` and `grep` as static programs"*)
- **Area:** 10 (Native programs)
- **What you could do before:** `heather write-elf` (`crates/cli/src/native/elf.rs`, 1,331L) and `heather compile-owned --elf` built certified static Linux x86-64 ELFs with real `stdin`/`stdout`/file/`argv` I/O tested against GNU coreutils (`crates/cli/tests/native_{tools,cat,utf8}.rs`): `cat`, `cat FILE...`, `yes`, `echo`, `head -c/-n`, `tail -c +7`, `wc -l/-clw`, `tr a-z A-Z`, `grep -F`, `tac`, `sort` (1 MiB arena), `utf8check` (~3.7 KB), `untab`, `wc_c`, `echo_fresh`.
- **What happens today:** Zero CLI support for emitting static Linux ELFs or compiling I/O syscalls (`crates/k1-cli/src/lib.rs:105-169`). Only pure Linux world specs (`lib/std/sys/os/linux/*`, `examples/compiler-sketch/world.hthr`) and an internal unverified C99 selfcheck ELF test (`crates/k1-codegen/tests/selfcheck_elf.rs`) exist.
  - Searches: (1) `git grep -E 'io_elf_file|write_elf|emit_elf' -- crates/k1-cli/` → 0 hits; (2) `git grep -E 'tr_upper|wc_c|utf8check|cat_tool' -- crates lib` → 0 hits.
- **Who used it:** Standalone CLI tool demos (`examples/utf8/utf8check.hthr`, `examples/owned-native/{filters,fresh}.hthr`).
- **Why it matters:** Users cannot yet build standalone runnable Linux tools like `wc`, `tr`, `cat`, or `utf8check` in Heather.
- **How to get it back:** Complete Part G of `docs/native/compiler-design.md` (size: large; depends on Parts B–E).
- **How sure:** Certain.

### N-03 — `heather build --owned` narrowed to 16 hardcoded Rust kernels and broken on GCC 15/16
- **Class:** C + E (replaced arbitrary user `owned fn` compilation with 16 hardcoded Rust C99 templates pinned to GCC 14.2.0; still emits RIP-verified System V `.o` certificates for those 16 on GCC 14.2.0)
- **Area:** 10 (Native programs)
- **What you could do before:** `heather compile-owned <file.hthr> <fn>` compiled arbitrary user `owned fn` source directly to x86-64 without depending on GCC.
- **What happens today:** `crates/k1-cli/src/build/owned.rs:6-15,78-79` accepts **no `.hthr` input** and compiles only the 16 hardcoded Rust kernels in `heather_k1_owned::ALL` (`crates/k1-owned/src/reference.rs:34-39`). Because verification relies on byte-pinned GCC 14.2.0 templates (`templates.rs`), **14/16 fail on GCC 15.3.0** (`crates/k1-owned/README.md:17-24`) and **15/16 fail on GCC 16.2.0** (`issues/k1-owned-kernels-gcc-pin.md:11-14`) with `unsupported .text encoding`.
  - Searches: direct read of `crates/k1-cli/src/build/owned.rs:6-15,78-79`, `crates/k1-owned/README.md:17-24`, `issues/k1-owned-kernels-gcc-pin.md:11-23`.
- **Who used it:** Drop-in `.o` demos and workspace tests (9 owned tests are currently failing on GCC 16.2.0 master per `master-failures.json`).
- **Why it matters:** Even the 16 built-in owned kernels fail on modern Linux distros shipping GCC 15/16, and users cannot write custom ones.
- **How to get it back:** Replace `k1-owned` with `lib/native/` direct x86-64 emission (Part D) or add a version-independent x86 decoder (size: medium–large).
- **How sure:** Certain.

### N-04 — Foreign object lifting & drop-in auditing (`heather lift-obj`, `heather audit-obj`) dropped without a decision
- **Class:** A (lost by accident: zero mentions in `docs/native/compiler-design.md` including §16 & §18, zero mentions in `k1-cutover-plan.md`, `k1-cutover-decisions.md`, or `k1-language-cut-list.md`)
- **Area:** 10 (Native programs)
- **What you could do before:** `crates/cli/src/lift_obj.rs` (1,665L) decoded 120+ x86-64 GCC `-O2` instruction forms from ELF64 `.o` files and emitted kernel-checked `assemble(...) = bytes` proofs; `crates/cli/src/audit_obj.rs` (822L) audited `.o` files/dirs against `--proofs` modules into `PROVED DROP-IN` / `LIFTED` / `REFUSED` / `GRAY` reports (`examples/owned-native/{mode1,mode1_loop}.hthr`, `crates/cli/tests/native_lift_obj.rs` 785L).
- **What happens today:** Completely absent.
  - Searches: (1) `git grep -E 'lift-obj|audit-obj|lift_obj|audit_obj' -- crates lib` → 0 hits; (2) `git grep -E 'PROVED DROP-IN|LIFTED \(bytes only\)' -- crates lib` → 0 hits; (3) `git grep -E 'lift-obj|audit-obj' -- docs/native/compiler-design.md docs/kernel/k1-*` → 0 hits.
- **Who used it:** Drop-in verification of existing C/GCC `.o` libraries (`PRINCIPLES.md:28`, `docs/research-tree-map.md:29`).
- **Why it matters:** Auditing/lifting existing foreign `.o` files ("Mode 1") disappeared completely from both the CLI and the new compiler roadmap.
- **How to get it back:** Decide whether to port `lift-obj`/`audit-obj` on top of `lib/x86/` (Rattle's x86-64 decoder) or drop explicitly (size: medium).
- **How sure:** Certain.

### N-05 — Linked certified Heather inside Rust (`crates/linked`, 100 `.s` files, `HEATHER_LEXER=linked`) removed
- **Class:** A (feature-level loss for `HEATHER_LEXER=linked`, linked `cc_solve`/`cutsat_solve`, 70 linked data-structure kernels — `k1-cutover-plan.md:68` bulk-deleted `crates/linked` without deciding their fate) + B (self-compiled compiler/SHA-256/hash-table targets planned in `compiler-design.md:1071-1072,1185,1192-1193`)
- **Area:** 10 (Native programs)
- **What you could do before:** `crates/linked` (118 files, 14,983L: 17 `EXPORTS.tsv` `.s` files + 83 `OWNED.tsv` `.s` files + `CONSTANTS.tsv` + `kinds.rs`) linked certified x86-64 Heather directly into Rust via `global_asm!` (`HEATHER_LEXER=linked` at 65.2 MB/s, `cc_solve`, `cutsat_solve`, `uf_find`/`uf_union`, `sha256`/`sha512`, 34 monomorphic + 36 polymorphic SoA data structures).
- **What happens today:** Deleted; zero compiled Heather runs inside the K1 Rust toolchain. `docs/research-tree-map.md:94-95,208` retains dangling links to `crates/linked`.
  - Searches: (1) `git grep -E 'heather_linked|HEATHER_LEXER|EXPORTS\.tsv|OWNED\.tsv' -- crates lib` → 0 hits; (2) `git grep -E 'global_asm!|extern "sysv64"' -- crates lib` → 0 hits.
- **Who used it:** Self-accelerated lexer/solvers inside legacy `crates/elab` and `crates/linked` benchmarks.
- **Why it matters:** Showcased Heather's own verified code running inside Heather's Rust toolchain.
- **How to get it back:** Rebuild via `lib/native/` once Part D `.o` emission and Part E ownership land (size: large).
- **How sure:** Certain.

### N-06 — Fast untrusted evaluator (`crates/run`) & `heather eval [--check]` replaced by narrower `heather run`; `csimp` unimplemented
- **Class:** E (`heather eval` → `heather run` via C99) + A (`crates/run` arena call-by-need evaluator & `--check`) + C (`crates/k1-codegen/src/eval.rs` internal strict `FRAME_LIMIT = 128`) + B (`csimp`: `docs/kernel/k1-language-cut-list.md:58`: *"Keep `csimp` as an opt-in verified `k1-codegen` table only"*)
- **Area:** 10 (Native programs)
- **What you could do before:** `crates/run/src/lib.rs` (2,613L) ran an arena call-by-need evaluator with verified `Prim` ops and `csimp` tables, powering `heather eval [--check]` on arbitrary expressions and types (`Char`, `String`, `BitVec`, ADTs, DFA tables).
- **What happens today:** `crates/k1-cli/src/run.rs:1-104` (`heather run`) compiles named functions via host `cc`/`gcc` (`SLOTS = 1 << 24`, `Nat`/`Bool`/`List<Nat>` only, refuses `*` and most `decreases`, no `--check`). `crates/k1-codegen/src/eval.rs:68` is an internal strict interpreter with `FRAME_LIMIT = 128` and zero `csimp` support.
  - Searches: (1) `git grep -E 'heather_run|csimp|Prim::SubNatNat' -- crates` → only C export symbol `"heather_run"` and 2 `syntax-v2` parser compat tokens for `csimp`; (2) `git grep -E '"eval"' -- crates/k1-cli/` → 0 hits.
- **Who used it:** `heather eval`, DFA table extraction (`examples/owned-native/matchers.hthr`), `scripts/float-conformance`.
- **Why it matters:** Evaluating arbitrary Heather terms without C compilation or certifying evaluated outputs via `--check` is gone.
- **How to get it back:** Add `heather eval` over `k1-arena` + value printer (M-10) and wire `csimp` into `k1-codegen` (size: medium).
- **How sure:** Certain.

### N-07 — All 87 legacy native example files sit broken on `origin/master`
- **Class:** A (opponent pass reclassified E → A: nothing replaced these 87 verified native example files; `issues/k1-legacy-examples-and-web.md:15-19` is still an undecided proposal; partial C coverage via unverified C99 `examples/first-steps/sum.hthr` and 11 files in `lib/native/examples/`)
- **Area:** 10 (Native programs)
- **What you could do before:** All 87 files across `examples/{binary-search (3), function-ir (1), owned-native (34), sort (3), utf8 (4), x86-native (42)}` built and passed `crates/cli/tests/native_*.rs`.
- **What happens today:** 82 of 87 files are byte-identical to `legacy-final-2026-12` and fail to check or build; the other 5 (`README.md` files) carry only a `> **Previous toolchain.**` banner (`examples/README.md:41-48`).
- **Who used it:** Contributors and users learning native Heather.
- **Why it matters:** 87% of `examples/` fails if a user tries to run it.
- **How to get it back:** Move broken legacy examples to `examples/legacy/` (small) and port key demos (`binary-search`, `sort`, `crc32`, `utf8`) as `lib/native/` reaches Parts D–E.
- **How sure:** Certain.

### N-08 — Real compiled native algorithms (`binary-search`, `sort`, `utf8`, `levenshtein`, `crc32`, `memchr8`, `swar_table`, `regex`, `sha256`/`sha512`)
- **Class:** B (`docs/native/compiler-design.md:1192-1193` deciding targets: `sum`, `memchr`, CRC-32, in-place sort, hash table lookup, SHA-256; §15 regex) + C (partial `lib/native/examples/` progress) + A (`utf8` native binary and `levenshtein` have no K1 native rebuild entry)
- **Area:** 10 (Native programs)
- **What you could do before:** All 9 algorithm suites were proved AND compiled to runnable x86-64 `.s`/ELF tested against C/Rust oracles.
- **What happens today (verified per algorithm):**
  - **Compiled to raw x86-64 bytes (`C`, no `.o`/C adapter, unoptimized):** `memchr` (`lib/native/examples/buffers.hthr`, `Refl()` proved in `machine.hthr:16`) and `lower_bound` (`buffers.hthr`, 451 B, compiles but exceeds 10M-step `Refl()` limit at 19M steps, `compiler-design.md:1058-1059`).
  - **Read into IR only, refused by `compile` (`B`/`C`):** `sort` (`lib/native/examples/sort.hthr`, refused on double-loop stale buffer, `issues/native-reader-one-loop-for-all-values.md`) and `crc32` (`crc32.hthr`, refused on missing constant tables).
  - **Pure `lib/std/` spec only, planned (`B`):** `SwissTable`, `sha2`/`sha2_stream`, `regex/*`.
  - **No native rebuild plan (`A`):** `utf8` (pure `lib/std/text/utf8.hthr` only) and `levenshtein` (no K1 module at all).
- **Why it matters:** Tracks concrete user-visible parity for Heather's flagship verified systems programs.
- **How to get it back:** Advance Parts B–E of `compiler-design.md`; port `levenshtein` if desired.
- **How sure:** Certain.

### N-09 — Native codegen speed benchmarks, processor model, and unoptimized native code speed
- **Class:** E (`scripts/bench-native` & `baseline.tsv` retired in `1d93ee12f` and replaced by check-only `scripts/perf`) + A (`heather perf-obj`/`perf-fit` CLI tools, dangling ref at `scripts/import-llvm-sched:6`) + B (processor cost model agreed to return in `compiler-design.md:623-624,852-855,1181`) + C (crate-local `k1-codegen/examples/decreases_bench.rs` & `k1-owned/examples/bench.rs` exist; unoptimized `lib/native` is 1.5×–5.5× slower than `gcc 13 -O2` at `compiler-design.md:869-879`, and strict C99 `decreases_bench` is 27×–25,000× slower than hand C on scalars) + F (e-graph optimizer in flight on `origin/claude/optimizer` +2,235L)
- **Area:** 10 (Native programs)
- **What you could do before:** `crates/linked/benches/baseline.tsv` + `scripts/bench-native` + `perf-obj`/`perf-fit` tracked native throughput and instruction counts (linked SHA-256 30.0 MB/s, scanner 65.2 MB/s, UF 9.2–15.6 ns/op).
- **What happens today:** `lib/native` raw bytes run at `sum` 1.44 vs `gcc -O2` 0.63 ticks/B, `memchr` 1.60 vs 0.64, `memcmp` 1.91 vs 0.64, `memcpy` 0.64 vs 0.43, `lower_bound` 800 vs 144 ticks/call (`compiler-design.md:869-879`); `profiles/llvm/*.json` (7 targets) are retained for Part D.
- **How to get it back:** Land `origin/claude/optimizer` (Part C), restore processor model (Part D), and add a `lib/native` benchmark mode to `scripts/perf`.
- **How sure:** Certain.

### N-10 — Dual front-ends (`runtime fn`), per-shape proof files, 16 C adapter files, and multi-MB generated source certificates dropped on purpose
- **Class:** D (`docs/native/compiler-design.md:51-53,59,121-124,1066-1068,1220-1225,1257`: *"The previous compiler had two front ends and two intermediate languages... We don't start a second one here... Settled on 2026-12-22: no new kind of `fn` for asking for code... Leave behind: Two front ends, two intermediate languages | A proof file for each code shape | Sixteen files for variants of the C calling adapter | Certificates generated as megabytes of source"*)
- **Area:** 10 (Native programs)
- **Why it matters:** Replaced ~252k lines of legacy native code and 7 MB generated certificates with a clean 11k-line proved Heather compiler (`lib/native/`).
- **How to get it back:** Leave dropped per design.
- **How sure:** Certain.
