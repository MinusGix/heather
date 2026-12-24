# Area 4: Library (`lib/`)

- **Before (`legacy-final-2026-12`):** `c2f4c5bd9c2843968b07a53b431d6c911b559959` (`1,053` non-`_tests` files = `1,050` `.hthr` + `3` `README.md`, `813,718` lines, `53,352` extracted declarations). *(The `766` `lib/_tests` files are audited in [05-tests.md](05-tests.md).)*
- **After (`origin/master` audit baseline):** `39bdada8724676dc062f6c8f508e2fd1701de959` (`1,013` `.hthr` files, `219k` lines, `33,436` extracted declarations across `lib/std/`, `lib/c0/`, `lib/k1/`, `lib/native/`, `lib/x86/`).
- **Automated extraction & matching pass:** Extracted all `53,352` legacy declarations vs `33,436` master declarations (`exact=7,750`, `rename=6,496`, `stmt=194`, `unmatched candidates=38,912`), then audited every folder module-by-module in three slices (4A Math & Core: 99 files; 4B Data/Algo/BitVec/Crypto/Parse/Text/Tactic: 255 files; 4C Systems/C0/Lang/Native/KernelModel: 699 files) followed by three adversarial opponent passes.
- **Surviving findings:** **47** (`LIB-A01`–`LIB-A10`, `LIB-A12`–`LIB-A16`, `LIB-B01`–`LIB-B15`, `LIB-C01`–`LIB-C17`; **1 removed** in opponent pass: `LIB-A11` `rounds_mono`, which exists unweakened as `rounds_le` in `lib/std/float/round/real.hthr:401-451`).

---

## Folder-by-Folder Comparison

| Legacy Folder | Legacy Files / Lines / Decls / Thms | Master Counterpart(s) | Master Files / Lines / Decls / Thms | Post-Opponent Disposition |
|---|---:|---|---:|---|
| `lib/std/(root)` | 2f / 83L / 0D / 0T | `lib/std/*.hthr` | 17f / 464L / 107D / 47T | `parser.hthr` → `parse.hthr` intact; `std.hthr` replaced by 17 domain facades (**E**: `LIB-A15`). |
| `lib/std/core/` | 12f / 2,587L / 381D / 229T | `lib/std/core/` (excl. `relation/`) | 19f / 3,653L / 765D / 479T | **Intact & expanded** (`fin`, `fintype*`, `perm`, `range`, `condition` added). |
| `lib/std/num/` (non-float) | 9f / 12,648L / 1,345D / 1,020T | `lib/std/num/` | 13f / 5,905L / 1,699D / 1,293T | `nat`/`int`/`rat`/`bounded*`/`sub_repr`/`creal_lipschitz` intact; `creal.hthr` misses algebra instances (**B**: `LIB-A02`) & `compress`/`rounded` (**C**: `LIB-A09`). |
| `lib/std/num/float/` | 25f / 19,978L / 1,833D / 1,239T | `lib/std/float/` | 25f / 9,341L / 1,780D / 1,168T | `dyadic`/`float`/`interval`/`literal`/`p3109*`/`project`/`round/{at,real}`/`series`/`eft` intact. **Heavy Class C truncation** across 12 files: `CReal::{exp,sin,cos}` (`LIB-A01`), IEEE-754 finite arith (`LIB-A03`), Higham `error_bound`/`gamma_prod`/`kahan` (`LIB-A04`), Padé `exp_off_grid`/`exp_total` (`LIB-A05`), `window_rounds`/`next_up_spec` (`LIB-A06`), `RealExpr::enclose_has` (`LIB-A12`). |
| `lib/std/algebra/` | 17f / 6,686L / 688D / 447T | `lib/std/algebra/` (19f) + `order/` (4f) | 23f / 2,934L / 552D / 347T | `order`/`lattice`/`fixpoint`/`galois` intact in `std/order/`; binomial weakened `CommSemiring`→`CommRing` (**C**: `LIB-A14`); `field_division`/`ordered_sign` rebuilding on `origin/claude/design-division` (**F**: `LIB-A16`). |
| `lib/std/analysis/` | 11f / 4,998L / 320D / 260T | `lib/std/analysis/` | 16f / 1,976L / 269D / 203T | Expanded with `calculus/{derivative,mean_value,integral,ftc,taylor}`. Missing `real_atanh.hthr` (**A**: `LIB-A07`); truncated `exp`/`log`/`log_law` (**C**: `LIB-A01`), `complete` (`LIB-A02`), `sequence`/`DerivOn::of_approx` (`LIB-A07`), weakened `Image::sup` (`LIB-A10`). |
| `lib/std/relation/` | 5f / 1,917L / 216D / 139T | `lib/std/core/relation/` | 7f / 1,363L / 242D / 152T | **Intact & expanded.** |
| `lib/std/locale/` | 7f / 1,446L / 144D / 68T | `lib/std/topology/locale/` | 8f / 670L / 160D / 75T | **Intact & expanded.** |
| `lib/std/itree/` | 11f / 6,035L / 466D / 228T | `lib/std/codata/{itree,coitree}/` | 11f / 4,418L / 610D / 388T | Finite `itree/*` intact (incl. `state`, `trace`). `CoTree` bumped `Sort(0)→Sort(1)` & `Eutt` weakened to trace equivalence (**C**: `LIB-A13`); `Eutt::{mrec,rec}_cong`/`Bisim::mrec_iter` missing (**C**: `LIB-A08`). |
| `lib/std/data/` | 89f / 72,165L / 5,792D / 3,834T | `lib/std/data/` + `core/{fin,fintype*,perm}` + `sys/machine/*_frame` | 92f / 14,612L / 3,082D / 1,802T | **Severe Class C hollowing:** 33f intact, **3f dropped** (`swiss_swar`, `store_path`, `span_set_rels`, **A**), **53f hollowed** to 3%–45% of legacy theorems (`LIB-B01`–`LIB-B07`) — overwhelmingly pure functional proofs (only 18 `owned fn`s existed across 4 legacy files). |
| `lib/std/algo/` | 4f / 5,067L / 259D / 179T | `lib/std/data/graph/` + `sys/regalloc.hthr` | 5f / 1,546L / 290D / 156T | `kruskal` intact (52T→66T). **3/4 Class C** (`LIB-B08`): `regalloc` quadratic `check_alloc` + dropped `zero_spills` & interval-tree verifier; `dijkstra` linear scan; `kruskal_paths` disconnected from `buf_explain`. |
| `lib/std/bitvec/` | 22f / 8,566L / 927D / 684T | `lib/std/data/bitvec/` + `std/word.hthr` | 24f / 4,170L / 942D / 649T | **Strong port:** 16f intact, 1f **E** (`bitvec_loop`), 5f **C** targeted lemma gaps (`BitVec::toNat_sub` in 29 legacy files, 32/64-bit byte-swaps, `low_mask`; `LIB-B09`). |
| `lib/std/crypto/` | 2f / 863L / 101D / 43T | `lib/std/crypto/` | 2f / 790L / 195D / 120T | `sha2` intact; `sha2_stream` expanded (33T→101T) but dropped 5 concrete `u32`/`u64` bridge lemmas (**C**: `LIB-B11`). |
| `lib/std/parser/` | 8f (incl. `README.md`) / 1,210L / 140D / 47T | `lib/std/parse/` | 7f / 921L / 166D / 61T | 6 `.hthr` files intact & expanded; `Consumes`/`Sound` downgraded `class`→`struct` & `README.md` dropped (**C**: `LIB-B12`). |
| `lib/std/text/` | 13f / 6,164L / 600D / 333T | `lib/std/text/` | 11f / 3,262L / 610D / 361T | 10f intact & expanded. `regex/{native,matcher}.hthr` deferred to new native IR (**B**: `LIB-B10`); `regex_decls` dropped (**C**: `LIB-B10`). |
| `lib/std/tactic/` | 117f / 71,755L / 5,151D / 1,232T | `lib/std/tactic/` + Rust `elab-v2-arena`/`k1-omega`/`k1-derive` | 49f / 17,760L / 2,501D / 1,037T | **Only 4 pieces connect to live `by`:** `bool_taut`, `bv_decide` (`bv/*`), `ground`, `arith/ring` (plus `k1-derive` for `decidable_eq`/`ext`). 9f **E** (replaced by Rust/K1 built-ins), 31f **C** (28 un-wired engines + `tactics` + `tactic` + `derive` + `norm_num_real`), 7f **B** (`hgrind`/`cutsat_reify`), 69f **A** (`solver_*` 17f, `cc_*`/`cdcl_*` 46f, 4 `Tac` helpers, `cast`, `interval_tactic`; `LIB-B13`–`LIB-B15`). |
| `lib/std/arch/` | 39f / 26,213L / 2,300D / 1,101T | `lib/std/sys/arch/` (being replaced by `lib/x86/` 513f / 4,925T) | 41f / 9,058L / 1,238D / 323T | 4f intact; 35f **D,C** (`LIB-C01`: 70.6% theorem drop while slated for retirement in favor of Rattle `lib/x86/`). |
| `lib/std/machine/` | 14f / 5,209L / 557D / 327T | `lib/std/sys/machine/` | 15f / 3,446L / 712D / 458T | 13f intact/expanded; `laid.hthr` lost `laid record` deriver (**C**: `LIB-C02`). |
| `lib/std/os/` | 18f / 6,627L / 544D / 264T | `lib/std/sys/os/` | 20f / 2,793L / 455D / 204T | 8f intact/expanded; 9 `linux/x86_64/*` lost ~50% theorems (`220T→111T`) + `elf64::load` omitted from `linux.hthr` (**C**: `LIB-C03`). |
| `lib/c0/` | 74f / 174,428L / 5,977D / 4,364T | `lib/c0/` (26f) + `lib/k1/` (24f) + `lean/k1/` | 26f / 11,606L / 1,939D / 861T | 12f intact; 9f promoted as abstract uninstantiated shells (**C**: `LIB-C04`); 23f K0 DeLaM metatheory retired (**D**: `LIB-C05`); 30f C0/K0.5 retired while K1-in-K1 native self-host planned (**D,B**: `LIB-C06`). |
| `lib/lang/` | 182f / 125,214L / 8,248D / 4,073T | `lib/k1/syntax/lexer.hthr` (1f) + `std/data/vec/sorting.hthr` | — | `list_algos` intact; 28f `lexer/` shrunk to 144L/6T stub (**C,B**: `LIB-C07`); 63f `owned_pin*` retired (**D**: `LIB-C08`); 81f `ownership/` rebuilding on `origin/claude/ownership-design` (**F**: `LIB-C08`); 6f `facts/` rebuilding on `origin/claude/optimizer` (**F**: `LIB-C09`); 3f `meta fn` retired (**D**: `LIB-C10`). |
| `lib/native/` | 368f / 251,922L / 17,173D / 7,323T | `lib/native/` (46f) + `lib/x86/` (513f) | 46f / 11,296L / 1,659D / 845T | 279f dual-IR retired (**D** + **C/B/F**: `LIB-C11`); 34f `runtime fn` retired (**D**) + 13f `arena`/`word_map` planned (**B**: `LIB-C12`); 13f native SHA-256/512 planned (**B**: `LIB-C13`); 17f native DS kernels missing (**A,B**: `LIB-C14`); **8f CT taint + L1/L2 cache/MLP proofs lost with NO plan (A)** + `x86_64_cost` (**B**: `LIB-C15`); 2f native solvers planned (**B**) + `snapshot_native` retired (**D**: `LIB-C16`). |
| `lib/kernel_model/` | 4f / 1,937L / 187D / 109T | `none` | 0 | All 4 files retired with `crates/kernel` (`probe.rs`/`runs.rs`) (**D**: `LIB-C17`). |
| **Total** | **1,053f / 813,718L / 53,352D** | | **1,013 `.hthr` files** | **0 unread** in `ledger.tsv` |

---

## Part 1: Core, Numbers, Floats, Algebra, Analysis & Codata (`LIB-A01`–`LIB-A16`, 99 Files)

### `LIB-A01` — All `CReal` transcendental functions (`exp`, `sin`, `cos`, `log`) and their analytic laws are gone
- **Class:** **C** *(reclassified `A -> C` in opponent pass: all 7 counterpart files exist on master as truncated ports)*
- **Area:** 4 (Library — `std/num/float`, `std/analysis/real`)
- **What you could do before:** `lib/std/num/float/{elementary_real,exp_law,trig_law,elementary}.hthr` and `lib/std/analysis/real/{real_exp,real_log,real_log_law}.hthr` defined `CReal::exp` (`elementary_real.hthr:51`), `CReal::sin` (`:276`), `CReal::cos` (`:278`), `CReal::log_rat` (`elementary.hthr:283`), and `CReal::log` (`real_log_law.hthr:237`), and proved `exp_add`, `exp_pos`, `exp_deriv` (`real_exp.hthr:243`), `sin_add`, `cos_add`, `sin_sq_add_cos_sq`, `exp_log`, `log_exp`, `log_mul`, `exp_inj`.
- **What happens today:** All 7 files exist on master (`lib/std/float/elementary/{core,real,exp_law,trig_law}.hthr`, `lib/std/analysis/real/{exp,log,log_law}.hthr`), keeping series definitions and unverified dyadic enclosures (`real.hthr` 91L/4T, `exp_law` stops at `exp_rat_le_nonneg`, `trig_law` stops at `cos_sum_respects`, `analysis/real/exp` handles rational `exp_series` only, `log` defines only `atanh_rat`, `log_law` never defines `log_rat` or `log`).
  - Searches on master: `CReal::exp(`, `exp_rat_add`, `sin_rat_add`, `CReal::log(`, `log_rat`, `exp_log`, `log_mul`, `exp_deriv` → **0 hits** (`sin_sq_add_cos_sq` hits only formal power series in `hurwitz.hthr:222`).
- **Who used it:** `CReal::exp` 8 files (4 non-test), `real_log` 6 files, `real_exp` 6 files, `CReal::exp_add` 4 files.
- **Why it matters:** Without `CReal::{exp,sin,cos,log}` and their identities, real analysis and verified transcendental floating-point proofs cannot even state correctness of `exp`/`log`/`sin`/`cos`.
- **How to get it back:** Port the missing `CReal` definitions and laws from `legacy-final-2026-12` (medium–large; depends on `LIB-A02`).
- **How sure:** Certain.

### `LIB-A02` — `CReal` disconnected from the algebra & analysis class hierarchy (`OrderedField<CReal>`, `CauchyComplete<CReal>`, `OrderComplete<CReal>`)
- **Class:** **B** (`OrderedField<CReal>` & superclasses) + **C** (`complete.hthr` completeness) *(reclassified `A -> B/C` in opponent pass)*
  - **Decision quote:** `issues/one-algebra-hierarchy.md:17-19` (`status: open`, 2026-12-23): `- [ ] An instance for CReal. Then uniform_integral and the fundamental theorem hold for the reals too. Until then Rat::integral gives integrals over rational points with a real value.` Also `origin/claude/design-division:docs/language/division-design.md:427`.
- **Area:** 4 (Library — `std/num`, `std/analysis/real`)
- **What you could do before:** `lib/std/num/creal.hthr` instantiated `CommRing<CReal>`, `OrderedRing<CReal>`, `OrderedField<CReal>`, `Archimedean<CReal>`, and `CReal::ofRat_hom` (`:1603`); `lib/std/analysis/real/real_complete.hthr` instantiated `CauchyComplete<CReal>` (`:136`), proved `CReal::located_sup` (`:141`), and instantiated `OrderComplete<CReal>` (`:147`).
- **What happens today:** `lib/std/num/creal.hthr:719-737` has 10 `calc` relation instances (`Trans`/`Symmetric`), but **0** algebra/order instances; `lib/std/analysis/real/complete.hthr` (80L) proves only standalone concrete `CReal::cauchy_complete` (L26) over an ad-hoc `Near` predicate, omitting `CauchyComplete<CReal>`, `OrderComplete<CReal>`, and `CReal::located_sup`.
  - Searches on master: `OrderedField<CReal`, `CauchyComplete<CReal`, `OrderComplete<CReal`, `CommRing<CReal` → **0 hits**; `located_sup` → 4 hits (class method/callers only, 0 `CReal` proofs).
- **Who used it:** `CReal::ofRat_hom` 9 files (6 non-test), `real_complete` 6 files.
- **Why it matters:** None of master's generic calculus or analysis (`derivative`, `mean_value`, `integral`, `ftc`, `taylor`, `closed_interval`, `supremum`) can be applied to `CReal` today.
- **How to get it back:** Finish `issues/one-algebra-hierarchy.md:17` and port `CauchyComplete`/`OrderComplete`/`located_sup` to `complete.hthr` (medium).
- **How sure:** Certain.

### `LIB-A03` — All IEEE-754 finite arithmetic correctness, sign, commutativity, and error-model theorems missing (`std/float/arith.hthr`)
- **Class:** **C** *(reclassified `A -> C` in opponent pass: `lib/std/float/arith.hthr` exists with definitions + 17 NaN/Inf theorems)*
- **Area:** 4 (Library — `std/num/float`)
- **What you could do before:** `lib/std/num/float/arith.hthr` (1,086L, 79T) proved `Finite::{add,sub,mul,fma,div,sqrt,convert}_correct` (L144–224), `*_sign`/`*_zero`, `Format::model_of`/`Finite::*_model` (L329–371), and `Finite::{add,mul}_comm` (L380–385).
- **What happens today:** `lib/std/float/arith.hthr` (284L, 17T) defines `fadd`..`fconvert` (L33–85) and proves only 17 NaN/Inf/signed-zero theorems (L228–284); **0** `RoundsTo` correctness, sign, commutativity, or standard error-model theorems exist for IEEE-754 operations. (P3109 `p3109/ops.hthr` proves `op_*_projects` for P3109 only.)
  - Searches on master: `add_correct`, `mul_correct`, `sqrt_correct`, `fadd_` → **0 hits**; `RoundsTo(F, m, radd(fval` → 4 hits (all hypotheses in `eft.hthr`, 0 proofs about `fadd`).
- **Who used it:** `add_correct` 6 files, `mul_correct` 4 files, `sqrt_correct` 2 files.
- **Why it matters:** Users cannot connect IEEE-754 `fadd`/`fmul`/`fdiv`/`fsqrt` operations to `RoundsTo` or Higham's standard model.
- **How to get it back:** Port the ~60 finite arithmetic theorems from `legacy-final-2026-12:lib/std/num/float/arith.hthr` (medium).
- **How sure:** Certain.

### `LIB-A04` — Higham floating-point error analysis (`error.hthr`), summation & Kahan compensation (`summation.hthr`), and `CReal`-level float error/sqrt theorems (`float_real.hthr`)
- **Class:** **C** *(reclassified `A -> C` in opponent pass: all 3 files exist as definition/preamble stubs)*
- **Area:** 4 (Library — `std/num/float`)
- **What you could do before:** `error.hthr` (638L, 39T) proved `Format::subnormal_error` (L474), `Format::error_bound` (L499), `gamma_add`/`gamma_mono`/`theta_mul`/`Format::gamma_prod` (L634); `summation.hthr` (206L, 7T) proved `Format::rec_sum_error` (L178) and `Finite::kahan_step` (L191); `float_real.hthr` (517L, 33T) proved `Finite::*_real`, `sqrt_rounds_*`, and `Format::real_{error,relative,faithful_error}`.
- **What happens today:** `lib/std/float/error.hthr` (87L, 9T) stops after defining `gamma`/`prod_one_add`; `summation.hthr` (45L, 4T) stops at `rec_sum_cons`; `float_real.hthr` (17L, 7T) has only 7 `ofRat` bridge lemmas.
  - Searches on master: `error_bound`, `gamma_prod`, `kahan`, `rec_sum_error`, `real_error`, `sqrt_rounds` → **0 hits**.
- **Who used it:** `error_bound` 3 files; self-contained capstone modules for verified numerical analysis.
- **Why it matters:** Eliminates all Higham rounding-error bounds, recursive summation bounds, and Kahan compensated summation proofs.
- **How to get it back:** Port the truncated proof bodies from `legacy-final-2026-12` (medium; depends on `LIB-A03`).
- **How sure:** Certain.

### `LIB-A05` — Hermite-Padé irrationality `exp_off_grid` (`pade.hthr`) and Table Maker's Dilemma `Float::exp_total` (`transcendental.hthr`)
- **Class:** **C** *(reclassified `A -> C` in opponent pass: both files exist as partial ports)*
- **Area:** 4 (Library — `std/num/float`)
- **What you could do before:** `pade.hthr` (745L, 36T) proved `CReal::exp_apart_lattice` (L678) and `Format::exp_off_grid` (L727); `transcendental.hthr` (305L, 21T) proved `Float::{exp,log}_correct`, `Format::exp_search_ends` (L267, TMD termination), and total correctly-rounded `Float::exp_total` / `exp_total_correct` (L277–288).
- **What happens today:** `lib/std/float/pade.hthr` (188L, 14T) stops at `pade_rem_coarse`; `lib/std/float/elementary/transcendental.hthr` (87L, 11T) covers only special values (`0`, `±∞`, `NaN`) and `exp_fin_box` (`RoundedBox`, not `RoundsToReal`).
  - Searches on master: `exp_off_grid`, `exp_apart_lattice`, `exp_total`, `exp_search_ends`, `float_exp_correct`, `float_log_correct` → **0 hits**.
- **Who used it:** `exp_off_grid` 2 files, `exp_total` 2 files.
- **Why it matters:** Drops the flagship proof that Table Maker's Dilemma search for `exp` terminates on every IEEE-754 float input.
- **How to get it back:** Port remaining `pade.hthr` and `transcendental.hthr` proofs (medium; depends on `LIB-A01`).
- **How sure:** Certain.

### `LIB-A06` — Sub-exponent window rounding (`window_rounds`) and `next_up`/`next_down` spec theorems (`round/core.hthr`)
- **Class:** **C** *(reclassified `A -> C` in opponent pass: both files exist as partial ports)*
- **Area:** 4 (Library — `std/num/float`)
- **What you could do before:** `window.hthr` (634L, 39T) proved `Format::window_rounds_at` (L612) and `Format::window_rounds` (L626); `round.hthr` (2,760L, 218T) proved `Finite::next_up_spec` (L2234), `next_down_spec` (L2244), `next_up_spacing`, `next_up_gap`, `rounds_ge_down`, `rounds_le_up`.
- **What happens today:** `lib/std/float/window.hthr` (102L, 22T) stops at `win_fits` (L93); `lib/std/float/round/core.hthr` (665L, 73T) defines `next_up`/`next_down`/`IsNextUp`/`IsNextDown` (L328–349) with **0** proofs connecting `next_up` to `IsNextUp` or spacing/gap bounds.
  - Searches on master: `window_rounds`, `next_up_spec` → **0 hits**; `next_up` → definitions only (`round/core.hthr:321-335`).
- **Who used it:** Self-contained float-rounding infrastructure (`next_up_spec` 1 file).
- **Why it matters:** Without `next_up_spec` and `window_rounds`, float ULP-spacing proofs and window-reduced rounding proofs cannot be instantiated.
- **How to get it back:** Port the missing theorems from `legacy-final-2026-12` (small–medium).
- **How sure:** Certain.

### `LIB-A07` — Missing `real_atanh.hthr`, limit-of-derivatives `DerivOn::of_approx`, and sequence theorems (`mul`, `squeeze`, `converges_of_cluster`)
- **Class:** **A** (`real_atanh.hthr` wholly missing) + **C** (`calculus/derivative.hthr` & `sequence.hthr` missing theorems) *(split in opponent pass)*
- **Area:** 4 (Library — `std/analysis`)
- **What you could do before:** `lib/std/analysis/real/real_atanh.hthr` (261L, 18D, 16T) proved `DerivOn::atanh_poly` (L56), `geom_sq_mul` (L85), `atanh_tail` (L161); `real_fn_limit.hthr:107` proved `DerivOn::of_approx`; `sequence.hthr` proved `Converges::{eventually_bounded,mul,squeeze}` (L161,176,229), `CauchySeq::converges_of_cluster` (L271), and `Contraction::affine` (L488).
- **What happens today:** `real_atanh.hthr` has no counterpart on master; `calculus/derivative.hthr` omits `DerivOn::of_approx`; `sequence.hthr` omits `mul`, `squeeze`, `converges_of_cluster`, `eventually_bounded`, `Contraction::affine`.
  - Searches on master: `of_approx`, `atanh_poly`, `SeqConverges::mul`, `squeeze`, `converges_of_cluster` → **0 hits**.
- **Who used it:** `real_atanh` 4 files (2 non-test), `Converges::mul` 2 files, `DerivOn::of_approx` 1 file.
- **Why it matters:** Blocks power-series differentiation (`exp_deriv`, `log`) and basic sequence convergence proofs (`mul`, squeeze theorem).
- **How to get it back:** Port `real_atanh.hthr` and the 6 missing analysis theorems (small).
- **How sure:** Certain.

### `LIB-A08` — Coinductive ITree recursion body-congruence (`Eutt::mrec_cong`, `Eutt::rec_cong`) and `Bisim::mrec_iter` missing
- **Class:** **C** *(reclassified `A -> C` in opponent pass; `iter_from_bind` sub-claim narrowed because `CoTree::iter_from` is definitionally `bind` on master)*
- **Area:** 4 (Library — `std/itree`)
- **What you could do before:** `lib/std/itree/coitree_rec.hthr` proved `Eutt::mrec_cong` (L690, varying both bodies and trees), `Eutt::rec_cong` (L728), and `Bisim::mrec_iter` (L1122).
- **What happens today:** `lib/std/codata/coitree/rec.hthr` (113D/74T) proves only fixed-body `Bisim::mrec_cong` (L177), `Bisim::mrec_{bind,map}`, `Eutt::mrec_bind`, and `CoTree::rec_sound`.
  - Searches on master: `Eutt::mrec_cong`, `Eutt::rec_cong`, `mrec_iter` → **0 hits**.
- **Who used it:** `Bisim::mrec_iter` 1 file, `Eutt::rec_cong` 1 file.
- **Why it matters:** Prevents replacing a recursive handler body by an `Eutt`-equivalent handler or commuting `mrec` through `iter`.
- **How to get it back:** Prove body-congruence and `mrec_iter` in `lib/std/codata/coitree/rec.hthr` (small–medium).
- **How sure:** Certain.

### `LIB-A09` — `CReal::compress` and `CReal::rounded` dyadic compression missing from `std/num/creal.hthr`
- **Class:** **C** *(reclassified `A -> C` in opponent pass)*
- **Area:** 4 (Library — `std/num`)
- **What you could do before:** `lib/std/num/creal.hthr` provided `CReal::rounded` (L242) and `CReal::compress` (L303) to prevent exponential denominator growth in iterated `CReal` evaluation.
- **What happens today:** Absent from `lib/std/num/creal.hthr` (737L).
  - Searches on master: `CReal::compress` → 0 hits; `fn compress` → 2 hits (`x86/Arith/Shuffle.hthr` only); `rounded` in `lib/std/num/` → 0 hits.
- **Who used it:** `CReal::rounded` 1 file.
- **Why it matters:** Iterated constructive real arithmetic blows up rational denominators without dyadic compression.
- **How to get it back:** Port `rounded` and `compress` from `legacy-final-2026-12:lib/std/num/creal.hthr:242-340` (small).
- **How sure:** Certain.

### `LIB-A10` — Extreme Value / Supremum theorem weakened with 2 extra hypotheses (`Image::sup`), and `UnifContOn::{bounded,located,ivt_approx}` dropped
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 4 (Library — `std/analysis`)
- **What you could do before:** `lib/std/analysis/closed_interval.hthr` (733L, 29T) proved `UnifContOn::bounded` (L148), `UnifContOn::located` (L217), `UnifContOn::ivt_approx` (L311, constructive IVT over `Rat` with no `LocallyNonconst` or `CauchyComplete`), and `UnifContOn::sup` (L684, needing only `UnifContOn([a, b], f)`).
- **What happens today:** `lib/std/analysis/closed_interval.hthr:31-35` drops all four and provides only `Image::sup`, a 1-line wrapper around `K.located_sup` forcing the caller to supply two extra unproved hypotheses: `hf: Bounded(d, f, m)` AND `located: UpperLocated(Image(d, f))`.
  - Searches on master: `UnifCont::sup`, `UnifCont::bounded`, `ivt_approx` → **0 hits**; `UpperLocated(Image` → 1 hit (`closed_interval.hthr:31` hypothesis only).
- **Who used it:** `UnifContOn::bounded` 1 file, `UnifContOn::sup` 1 file, `UnifContOn::ivt_approx` 1 file.
- **Why it matters:** Textbook Class C weakening: callers must now hand-prove boundedness and upper-locatedness for every uniformly continuous function on `[a, b]`.
- **How to get it back:** Port `UnifContOn::{bounded,located,sup,ivt_approx}` from `legacy-final-2026-12:lib/std/analysis/closed_interval.hthr` (small).
- **How sure:** Certain.

*(Note: Draft `LIB-A11` (`rounds_mono` weakening) was **REMOVED** in the opponent pass — `lib/std/float/round/real.hthr:401-451` proves unweakened `nearest_even_mono`, `rounds_fin_le`, `rounds_le`, and `rounds_real_le` for all modes including `NearestEven` under non-strict `x <= y`.)*

### `LIB-A12` — `RealExpr` interval enclosure soundness & search weakened to single `CRBox` atoms (`std/float/creal_interval.hthr`)
- **Class:** **C** *(confirmed in opponent pass; corrected that legacy `RealExpr` did not include `Sqrt`)*
- **Area:** 4 (Library — `std/num/float`)
- **What you could do before:** `lib/std/num/float/creal_interval.hthr` proved `RealExpr::enclose_has` (`e.Wf() → e.enclose(n, p).HasReal(e.eval())`, L368) and `RealExpr::{lt,le,apart}_of_search` (L445–453) for compound `RealExpr` trees (`RRat, RReal, RAdd, RSub, RNeg, RMul, RPow, RInv, RBox`).
- **What happens today:** `lib/std/float/creal_interval.hthr:57-287` defines `RealExpr` and `real_expr_enclose` but never proves `real_expr_enclose_has`, `interval_mul_has_real`, or `interval_recip_has_real`; `enclosed_{lt,le,apart}_of_search` (L283–287) only cover single `CRBox` atoms.
  - Searches on master: `real_expr_enclose_has`, `RealExpr::enclose_has`, `interval_has_real(real_expr_enclose` → **0 hits**.
- **Who used it:** `enclose_has` 6 files (4 non-test).
- **Why it matters:** Prevents certifying interval-arithmetic bounds for compound real expressions.
- **How to get it back:** Port `interval_{mul,recip}_has_real` and `real_expr_enclose_has` (small).
- **How sure:** Certain.

### `LIB-A13` — `CoTree` bumped `Sort(0)` → `Sort(1)` and `Eutt` weakened from coinductive weak bisimulation to trace equivalence
- **Class:** **C** *(confirmed in opponent pass; underlying `codata → CoIndDecl` redesign decided in `k1-language-cut-list.md:48`)*
- **Area:** 4 (Library — `std/itree`)
- **What you could do before:** `lib/std/itree/coitree.hthr:39-43,171` put `CoTree<R>(E) : Type` (`Sort(0)`) and `Partial : Type → Type`; `coitree_eutt.hthr:105-112` defined coinductive weak bisimulation `codata Eutt` with `ERet`/`ETau`/`EVis` corecursion.
- **What happens today:** `lib/std/codata/coitree/core.hthr:19-23,425` wraps an existential `State: Sort`, forcing `CoTree<R>(E) : Sort(1)` and `fn Partial<R> → Sort(1)`, so `CoTree` cannot live in `Sort(0)` containers (`List`, `Option`, `Events.Resp`). `eutt.hthr:45-48` defines `Eutt` as bidirectional finite-trace refinement (`Program::Refines`), dropping coinductive `Eutt` destructors/corecursion. (Cross-ref kernel cause `K-08` in [06-kernel-trust.md](06-kernel-trust.md).)
  - Searches on master: `struct CoTree` (`core.hthr:19`), `fn Partial` (`core.hthr:425`), `coinductive Eutt` → 0 hits, `Eutt::to0` → 0 hits.
- **Who used it:** `CoTree` **34** files (17 non-test).
- **Why it matters:** Blocks storing partial/coinductive computations in standard `Sort(0)` containers and weakens coinductive bisimulation reasoning.
- **How to get it back:** Requires dependent/apomorphic `CoIndDecl` or `Type::M` in K1 (`K-08`, large).
- **How sure:** Certain.

### `LIB-A14` — Binomial theorem weakened `CommSemiring` → `CommRing` (`std/algebra/binomial.hthr`) and duplicate `algebra/classes.hthr` left behind
- **Class:** **C** (binomial weakening) + **B** (retiring duplicate `classes.hthr`: `issues/one-algebra-hierarchy.md:23-24`) + **D/E** (omitting intermediate ordered classes per `docs/library/algebra-hierarchy-design.md:72-79`) *(split in opponent pass)*
- **Area:** 4 (Library — `std/algebra`)
- **What you could do before:** `lib/std/algebra/difference.hthr:239` proved `CommSemiring::binomial` without negation (usable on `Nat`).
- **What happens today:** `lib/std/algebra/binomial.hthr:63` (`theorem CommRing::pow_add<K: CommRing>`) requires `CommRing` (negation), so `Nat` (`Nat::semiring` at L9) cannot use it. Meanwhile legacy equality-based `lib/std/algebra/classes.hthr` (195L) duplicates `ring/classes.hthr` (`issues/one-algebra-hierarchy.md:23-24`).
  - Searches on master: `class CommSemiring` → 1 hit (`classes.hthr:45` only, absent from `ring/classes.hthr`); `pow_add<K:` → `binomial.hthr:63` (`CommRing`).
- **Who used it:** `CommSemiring` 7 files; `difference.hthr` / `semiring.hthr` 24 files.
- **Why it matters:** Unnecessarily blocks `Nat` and other semirings from using the binomial theorem, and leaves two competing algebra hierarchies in `std/algebra`.
- **How to get it back:** Add `CommSemiring` (or prove `pow_add` over `Semiring` + `mul_comm`) and complete `issues/one-algebra-hierarchy.md:23-24` (small).
- **How sure:** Certain.

### `LIB-A15` — Single curated `lib/std/std.hthr` umbrella replaced by 17 per-domain sibling facades
- **Class:** **E** *(reclassified `C -> E` in opponent pass: intentional reorganization in `7d431d18f` + open `issues/std-prelude-facade.md`)*
- **Area:** 4 (Library — `lib/std/std.hthr`)
- **What you could do before:** `import std;` (`lib/std/std.hthr`, 38L) brought `logic`, `bool`, `option`, `result`, `pair`, `char`, `string`, `nat`, `int`, `rat`, `creal`, `list`, `vector`, `deque`, `fin`, `nat_map`, `union_find`, `tree`, `algebra`, `order`, `semiring`, `ordered_field` into scope at once.
- **What happens today:** `lib/std/std.hthr` (7L) exports only `data`, `core::when`, `num`, `tactic::{base,engines}`; callers must import `std::text`, `std::algebra`, `std::order`, `std::analysis`, `std::float`, `std::parse`, `std::topology`, `std::codata` separately.
- **Who used it:** Top-level convenience facade.
- **Why it matters:** Minor ergonomic change (`issues/std-prelude-facade.md` tracks a future implicit prelude).
- **How to get it back:** Leave or finish `issues/std-prelude-facade.md` (small).
- **How sure:** Certain.

### `LIB-A16` — `field_division.hthr` & `ordered_sign.hthr` missing on master, actively rebuilding on `origin/claude/design-division`
- **Class:** **F** *(confirmed in opponent pass; sub-claim about 23 missing division laws disproved because `by ring` proves them automatically on the branch)*
- **Area:** 4 (Library — `std/algebra`)
- **What you could do before:** `field_division.hthr` (269L, 23T) provided `x⁻¹` / `a / b` with auto-inferred nonzero proof; `ordered_sign.hthr` (168L) provided sign inference (`PositiveBy`, `NegativeBy`, `NonNegBy`).
- **What happens today:** Absent on `origin/master` (`39bdada87`); `lib/std/algebra/field.hthr` has only raw `K.inv(x, h)`. Active branch `origin/claude/design-division` (`3ab0e1a79`, 5 commits) adds `inv as ⁻¹`, `x / y` ≡ `x * y⁻¹`, `by sign` (`tactics/sign.rs`), 22 `register sign` directives, and lets `by ring` discharge all fraction laws automatically (`docs/language/division-design.md:72-80`).
  - Searches on master: `field_division`, `OrderedField::div`, `PositiveBy` → **0 hits**.
- **Who used it:** `field_division` **13** files (6 non-test), `ordered_sign` 2 files.
- **Why it matters:** Everyday field/analysis proofs are painful without `/` notation and automatic nonzero-proof discharge.
- **How to get it back:** Merge `origin/claude/design-division` (in flight).
- **How sure:** Certain.

---

## Part 2: Data Structures, Algorithms, BitVec, Crypto, Parse, Text & Tactics (`LIB-B01`–`LIB-B15`, 255 Files)

### `LIB-B01` — Tree & spatial search structures hollowed to minimal stubs (915 → 136 theorems, -85%)
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `wbtree.hthr` (4,168L, 170T), `interval_tree.hthr` (3,536L, 153T), `bit_tree.hthr` (3,118L, 177T), `static_btree.hthr` (3,008L, 126T), `seg_tree.hthr` (2,365L, 126T), `fenwick.hthr` (2,126L, 96T), `eytzinger.hthr` (1,767L, 67T) — **20,088L / 915 theorems** of verified pure data-structure invariants (only 5 `owned fn`s total across 2 files).
- **What happens today:** `lib/std/data/tree/{wbtree,interval_tree,bit_tree,static_btree,seg_tree,fenwick,eytzinger}.hthr` total **1,114L / 136 theorems (-85%)**:
  - `eytzinger.hthr:44-50` (67T → 4T): **0** general correctness proofs for `eytz_lower_bound` (only 2 `Refl()` examples).
  - `static_btree.hthr:46-54` (126T → 5T): **0** general search proofs (only 2 `Refl()` examples).
  - `interval_tree.hthr:47-55` (153T → 5T): lost all BST/augmented-max invariants, `remove`, `stab`, and `View` theorems.
  - `bit_tree.hthr:46-74` (177T → 7T): shrunk to 2-level 64×64 bitset with 0 proofs for `remove`/`inter`/`diff`/`min`/`max`/`next_ge`/`prev_le`.
  - `wbtree.hthr` (170T → 28T), `fenwick.hthr` (96T → 30T), `seg_tree.hthr` (126T → 57T) lost balance-preservation, `lower_bound_prefix_*`, and `find_first_*`.
  - Searches on master: `WBMap::view_set|IntervalTree::has_remove|eytz_lower_bound_spec|stree_lower_bound_spec|lower_bound_prefix_ge|find_first_unique` → **0 hits**.
- **Who used it:** 19 importers across legacy `lib/` (`bit_tree` 5, `eytzinger` 4, `interval_tree` 3, `fenwick` 3).
- **Why it matters:** These 7 flagship verified data structures currently exist on master mostly as unverified definitions plus `Refl()` smoke examples.
- **How to get it back:** Re-port the pure functional invariant/operation proofs from `legacy-final-2026-12` (large).
- **How sure:** Certain.

### `LIB-B02` — Maps and tries (`patricia_map`, `patricia_bits`, `byte_trie`, `nat_map`, `assoc`) hollowed (460 → 54 theorems, -88%)
- **Class:** **C** *(confirmed in opponent pass; corrected that `patricia.hthr:81-108` does keep general `patricia_lookup_{split,join,set}`)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `patricia_map.hthr` (162T), `patricia_bits.hthr` (86T), `byte_trie.hthr` (151T), `nat_map.hthr` (35T, **136 importers**), `assoc.hthr` (26T, 5 imp) — **9,681L / 460 theorems**.
- **What happens today:** `lib/std/data/map/{patricia,patricia_bits,byte_trie,nat_map,assoc}.hthr` total **482L / 54 theorems (-88%)**: `patricia.hthr` (162T → 12T) keeps `patricia_lookup_{split,join,set}` but drops general `set_other`/`remove`/`union`/`inter`/`diff`/`filter`/`PatriciaSet`; `patricia_bits` (86T → 4T); `byte_trie` (151T → 11T); `nat_map` (35T → 19T, drops `has_set_same/other`, `at_set_other_rw`); `assoc` (26T → 8T).
  - Searches on master: `PatriciaMap::has_inter|ByteTrie::view_set|AssocMap::at_set_other|NatMap::at_set_other_rw` → **0 hits**.
- **Who used it:** `nat_map` **136** files, `assoc` 5 files, `patricia_*`/`byte_trie` 3 files.
- **Why it matters:** `nat_map` was one of the most imported map modules in legacy Heather; maps/tries lost nearly 90% of their specification lemmas.
- **How to get it back:** Port missing map/trie lemmas from `legacy-final-2026-12` (medium–large).
- **How sure:** Certain.

### `LIB-B03` — Hash tables & filters: `swiss_swar.hthr` dropped (`A`), `xor_filter`, `robin_hood`, `swiss_table` weakened (`C`)
- **Class:** **A** (`swiss_swar.hthr`) + **C** (`xor_filter`, `robin_hood`, `swiss_table`) *(confirmed in opponent pass; corrected that `robin_hood.hthr:146-215` keeps `RHInvariant` def & lookup soundness while losing insertion/backshift-deletion preservation)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `swiss_swar.hthr` (737L, 104T, 4 imp: 8-lane SWAR control-word bitmask proofs), `xor_filter.hthr` (1,600L, 57T: `BitVec(8)` fingerprints + hypergraph peeling), `robin_hood.hthr` (3,365L, 112T: invariant preservation + backshift deletion + `view_set`/`view_remove`), `swiss_table.hthr` (2,403L, 118T: public-vs-physical refinement + 10 `owned fn`s).
- **What happens today:** `swiss_swar.hthr` is completely absent (0 hits for `swiss_swar|swar_match_avail|ctz_lane`); `xor_filter.hthr:5-64` (57T → 9T) downgraded to **1-bit `Bool` fingerprints** over a pre-peeled stack; `robin_hood.hthr` (112T → 24T) keeps `RHInvariant` and `rh_lookup_some_iff` but drops preservation under `rh_set`/`rh_remove` and backshift-deletion proofs (only `Refl()` test at L103); `lib/std/data/README.md:135-137` admits `swiss_table.hthr` omits SWAR, mutable storage, and public-vs-physical refinement.
- **Who used it:** `swiss_swar` 4 files, `swiss_table` 4 files, `robin_hood`/`xor_filter` 2 files.
- **Why it matters:** Downgrading `xor_filter` to 1-bit `Bool` fingerprints and dropping SWAR bitmask proofs removes the real algorithmic content of the hash-table library.
- **How to get it back:** Port `swiss_swar.hthr` and restore `BitVec(8)` peeling & `RHInvariant` preservation proofs (medium–large).
- **How sure:** Certain.

### `LIB-B04` — Heaps, sequences, buffers & `list_window` hollowed (585 → 68 theorems, -88%)
- **Class:** **C** *(confirmed in opponent pass; noted some `List::nth_update` lemmas live in `list/list.hthr:605-703` and `sys/machine/list_path.hthr:176-219`, while ~35+ window/slice lemmas are genuinely gone)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `indexed_heap.hthr` (138T, 4 imp), `min_heap.hthr` (23T), `deque.hthr` (55T), `skew_list.hthr` (117T), `trail_array.hthr` (139T, 6 imp), `list_window.hthr` (55T, **115 imp**), `bounded_list.hthr` (22T), `sparse_set.hthr` (36T) — **10,648L / 585 theorems**.
- **What happens today:** `heap/{indexed_heap,min_heap,deque}`, `list/{skew,window,bounded}`, `vec/trail_array`, `set/sparse` total **686L / 68 theorems (-88%)**: `indexed_heap` (138T → 7T, forcing `dijkstra` to abandon heaps in `LIB-B08`), `list/window` (55T → 10T, missing `nth_window`, `nth_put_window_*`, `window_window`, `split_last`, `split_at`, `take_all`), `skew` (117T → 5T), `deque` (55T → 6T), `trail_array` (139T → 8T), `sparse` (36T → 11T).
  - Searches on master: `IndexedMinHeap::view_decrease_key|SkewList::at_pop_front|Deque::at_push_back|TrailArray::get_rollback|nth_put_window` → **0 hits**.
- **Who used it:** `list_window` **115** files, `trail_array` 6, `indexed_heap` 4, `bounded_list`/`sparse_set` 3 each.
- **Why it matters:** `list_window` was a core proof utility across 115 modules, and hollowing `indexed_heap` directly degraded `dijkstra`.
- **How to get it back:** Port missing proofs from `legacy-final-2026-12` (medium–large).
- **How sure:** Certain.

### `LIB-B05` — Union-Find extensions & Incremental Congruence Closure hollowed (340 → 104 theorems; excl. base `union_find`: 264 → 37, -86%)
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `backtrack_union_find.hthr` (108T, **42 imp**), `diseq_union_find.hthr` (29T, 8 imp), `annotated_union_find.hthr` (25T, 4 imp), `union_find.hthr` (76T, 9 imp), `incremental_cc_{apart,complete,index,sound}.hthr` (102T, 17 imp).
- **What happens today:** `lib/std/data/uf/backtrack.hthr:1-110` (108T → 4T) contains ONLY 4 `Refl()` examples (`buf_restore`, `buf_restore_push`, `buf_commit_push`, `buf_bridge_reverse`, L104–110) and **0** `explain_sound`/`explain_complete`/`union_equiv_iff` proofs (breaking `kruskal_paths` in `LIB-B08`). `diseq` (29T → 3T), `annotated` (25T → 2T), `cc/complete` (25T → 2T), `cc/index` (35T → 4T), `cc/apart` (16T → 4T), `cc/sound` (26T → 18T); base `union_find` (76T → 67T) dropped dynamic `push_*`.
  - Searches on master: `BacktrackUnionFind::explain_accepted|buf_explain_sound|duf_rollback_apart|cc_close_countermodel` → **0 hits**.
- **Who used it:** `backtrack_union_find` **42** files, `incremental_cc*` 17 files, `union_find` 9, `diseq` 8.
- **Why it matters:** Backtracking union-find explanation proofs are the foundation for proof-producing congruence closure and `kruskal_paths`.
- **How to get it back:** Port `backtrack_union_find` and `incremental_cc_*` proofs from `legacy-final-2026-12` (medium).
- **How sure:** Certain.

### `LIB-B06` — E-Graph suite (18 files) lost 60% of theorems (223 → 90 theorems)
- **Class:** **C** *(confirmed in opponent pass; citation fixed to `compiler-design.md:566-567`; noted Class F overlap on `origin/claude/optimizer` `74bc518a6` which builds a separate 4,468L proved optimizer e-graph in `lib/native/optimize/`)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** 18 `std/data/egraph*.hthr` files (4,766L, 481D, 223T; `egraph` 25 imp, `egraph_extract` 15 imp, `egraph_rewrite` 11 imp).
- **What happens today:** 18 `lib/std/data/egraph/*.hthr` files (1,129L, 210D, 90T). `core.hthr:102-252` retains core denotational congruence (`eg_classes_agree`, `eg_merge_agrees`, `eg_close_agrees`), but 14 of 18 files shrunk sharply (`core` 60T→20T, `rebuild` 17T→4T, `extract_witness` 15T→4T, `optimal` 14T→5T, `index` 14T→3T, `extract_wave` 13T→4T, `history` 11T→4T, `search` 9T→2T, `session` 9T→2T).
  - Searches on master: `EGraph::rebuild_sound|eg_extract_optimal|eg_rebuild_congruent|eg_wave_complete` → **0 hits**.
- **Who used it:** `egraph` **25** files, `egraph_extract` 15, `egraph_rewrite` 11.
- **Why it matters:** General-purpose e-graph rebuilding, wave extraction, and optimality proofs are heavily depleted in `std/data`.
- **How to get it back:** Port remaining `std/data/egraph/` proofs or unify with `lib/native/optimize/` once `origin/claude/optimizer` lands (medium).
- **How sure:** Certain.

### `LIB-B07` — `collection_api` downgraded from typeclasses to structs with 0 instances; `store`, `view`, `set_solve` hollowed (`C`); `store_path` & `span_set_rels` dropped (`A`)
- **Class:** **A** (`store_path.hthr`, `span_set_rels.hthr`) + **C** (`collection_api`, `store`, `view`, `set_solve`, `dec_set`, `footprint`, `held`, `data.hthr`) *(confirmed in opponent pass; corrected that `collection_api.hthr:6-77` keeps 14 structs and dropped ~23 classes incl. `HandleAlloc`)*
- **Area:** 4 (Library — `std/data`)
- **What you could do before:** `collection_api.hthr` (398L, 37 classes, 7T, **27 imp**, 121 `instance`s across `std/data`), `store.hthr` (62T, **35 imp**), `store_path.hthr` (51T, 5 imp), `view.hthr` (46T, **23 imp**), `set_solve.hthr` (57T, 10 imp), `dec_set.hthr` (10T, **30 imp**), `footprint.hthr` (26T), `held.hthr` (20T), `span_set_rels.hthr` (4 `SetRelEntry` regs).
- **What happens today:** `store/collection_api.hthr` (85L, 14 plain `struct`s, 0T, 0 `inst fn`s across `std/data`), `store/store.hthr` (62T → 6T), `vec/view.hthr` (46T → 7T), `set/solve.hthr` (57T → 2T), `set/dec.hthr` (10T → 5T), `sys/machine/footprint_frame.hthr` (26T → 6T); `store_path.hthr` (only 5-decl test in `k1-corpus/wave8`) and `span_set_rels.hthr` are absent from `lib/`.
  - Searches on master: `Store::key_in|KeyIn::apart|HandleAlloc::alloc_two_first|span_within_entry|Store::retain_get` → **0 hits**.
- **Who used it:** `store` **35** files, `dec_set` **30**, `collection_api` **27**, `view` **23**, `set_solve` 10, `store_path` 5.
- **Why it matters:** Breaks generic collection polymorphism across `std/data` and drops widely imported `Store`/`View`/`Set` lemmas.
- **How to get it back:** Restore `class` definitions + `inst fn`s in `collection_api.hthr` and port `store_path`/`store`/`view`/`set_solve` (medium).
- **How sure:** Certain.

### `LIB-B08` — `std/algo/` algorithmic & proof weakenings in `regalloc`, `dijkstra`, and `kruskal_paths`
- **Class:** **C** *(confirmed verbatim in opponent pass)*
- **Area:** 4 (Library — `std/algo`)
- **What you could do before:** `std/algo/regalloc.hthr` (2,313L, 60T) proved direct linear-scan non-interference, zero-spill optimality when pressure `<= k` (`regalloc_zero_spills_of_pressure_le_k`, L2128), and interval-tree verifier soundness/completeness (`verify_reg_with_interval_tree_sound`, L2151–2296). `dijkstra.hthr` (1,316L, 59T) used `IndexedMinHeap` (`O((V+E) log V)`). `kruskal_paths.hthr` (147L, 8T) proved `buf_explain` soundness/completeness for `kruskal_paths`. *(Note: `kruskal.hthr` → `std/data/graph/kruskal.hthr` is intact & expanded 52T→66T.)*
- **What happens today:**
  - `lib/std/sys/regalloc.hthr:324-332` replaced direct linear-scan proof with a quadratic post-validator `check_alloc` (*"This scan costs quadratic time in the worst case"*) and dropped `regalloc_zero_spills_of_pressure_le_k` and all interval-tree verifier proofs (leaving 1 `Refl()` test at L429).
  - `lib/std/data/graph/dijkstra.hthr:296,319` downgraded the priority queue from `IndexedMinHeap` to linear `dijk_scan` over an unsorted `List<WEdge>` (`O(V·E)`).
  - `lib/std/data/graph/kruskal_paths.hthr:85-89` disconnected `kruskal_paths_chain`/`kruskal_paths_complete` from `buf_explain` (only 1 `Refl()` test at L89 calls `buf_explain(kruskal_paths(...))`) and dropped `kruskal_paths_equiv`.
  - Searches on master: `regalloc_zero_spills_of_pressure_le_k|verify_reg_with_interval_tree_sound|kruskal_paths_equiv` → **0 hits**.
- **Who used it:** Flagship verified algorithm suite (`std/algo/`).
- **Why it matters:** Textbook Class C degradation: files look "ported" while quietly losing optimality theorems, asymptotic complexity, and verifier proofs.
- **How to get it back:** Restore `IndexedMinHeap` (`LIB-B04`), `backtrack_union_find` (`LIB-B05`), `interval_tree` (`LIB-B01`), then re-prove `regalloc`, `dijkstra`, and `kruskal_paths` (medium).
- **How sure:** Certain.

### `LIB-B09` — Targeted `std/bitvec/` lemma gaps (`C` for 5 files) and `bitvec_loop` redesign (`E`)
- **Class:** **C** (5 files: `bitvec_{nat,bytes,shift_nat,bits,resize}`) + **E** (`bitvec_loop.hthr`, reclassified `B -> E` in opponent pass)
- **Area:** 4 (Library — `std/bitvec`)
- **What you could do before:** Overall strong port (16/22 files intact or expanded; `facts.hthr` adds 15 `register omega Word::*` rules), but 5 files dropped specific heavily used lemmas: `BitVec::toNat_sub` (**29** legacy files!), `add/sub/neg_eq_ofNat`, `toNat_band_le_left/right` (`bitvec_nat`); 6 32/64-bit byte-swap lemmas (`be_join_32/64`, `swap_bytes_32/64` in `bitvec_bytes`); 11 `low_mask`/shift-bor lemmas (`bitvec_shift_nat`); 24 `bxor_solve_*`/`single_bit_toNat`/`bit_at_bit_length_pred` lemmas (`bitvec_bits`); 18 resize/shift lemmas (`bitvec_resize`). And `bitvec_loop.hthr` supported arbitrary starting counters `i <= bound` (`BitVec::loop_up`), whereas `lib/std/core/range.hthr:32` (`Loop::count_by_rule`) always starts from `0` (**Class E**).
- **What happens today:** Modular/disjunctive subtraction exists as `toNat_sub_mod` (`signed.hthr:27`) / `Word::sub_known` (`facts.hthr:81`), but the direct lemmas above are absent.
  - Searches on master: `BitVec::toNat_sub\b|BitVec::be_join_32|BitVec::swap_bytes_64|BitVec::bxor_solve_0|toNat_band_low_mask_add` → **0 hits**.
- **Who used it:** `BitVec::toNat_sub` **29** files; `bitvec_nat` 210 importers, `bitvec_resize` 77, `bitvec_bytes` 57, `bitvec_shift_nat` 37.
- **Why it matters:** Low-effort convenience lemmas that avoid boilerplate in bitvector/systems proofs.
- **How to get it back:** Port the ~60 missing convenience lemmas into `lib/std/data/bitvec/` (small).
- **How sure:** Certain.

### `LIB-B10` — Native regex compiler (`regex/{native,matcher}.hthr`, `B`) & `regex_decls` (`C`)
- **Class:** **B** (`regex/native.hthr`, `regex/matcher.hthr`, reclassified `A -> B` in opponent pass) + **C** (`regex.hthr` → `regex/core.hthr` missing `regex_decls`)
  - **Decision quote:** `docs/native/compiler-design.md:48,1141-1149` (§15): `Agreed. A regular expression, a parser or a table lookup can have its own small compiler that ends in the intermediate language. It returns code with a proof, as §7 does, and shares everything below.`
- **Area:** 4 (Library — `std/text`)
- **What you could do before:** `std/text/regex/native.hthr` (1,036L, 73T, 2 `owned fn`: `regex_run`), `matcher.hthr` (612L, 24T, 2 `owned fn`: `regex_scan` + `native_matcher`), and `regex.hthr:247-342` (`regex_decls` compile-time regex generator).
- **What happens today:** 10/13 `std/text/` files are intact/expanded, while `native.hthr`, `matcher.hthr`, and `regex_decls` are absent (`crates/syntax-v2/src/parser.rs:612,672` keeps parser keywords only).
  - Searches on master: `regex_run|regex_scan|native_matcher_run|regex_decls` → **0 hits**.
- **Who used it:** `regex_decls` 6 files, `native.hthr` 3 files, `matcher.hthr` 1 file.
- **Why it matters:** Verified native regex compilation awaits the new `lib/native` IR + `generate` redesign.
- **How to get it back:** Rebuild over `lib/native/` per `compiler-design.md:1141-1149` (medium).
- **How sure:** Certain.

### `LIB-B11` — `std/crypto/sha2_stream.hthr` dropped 5 concrete `u32`/`u64` streaming-word bridge lemmas
- **Class:** **C** *(confirmed in opponent pass; corrected from 6 to 5 because `pieces_four` was generalized to `Sha2::pieces_head` at `sha2_stream.hthr:55`)*
- **Area:** 4 (Library — `std/crypto`)
- **What you could do before:** `lib/std/crypto/sha2_stream.hthr:315-445` proved 5 concrete `u32`/`u64` serialization bridge lemmas: `Sha2::spelled_update`, `length_words`, `be_bytes_word`, `length_spelled`, `fill_of_count`.
- **What happens today:** `sha2.hthr` (10T→19T) and `sha2_stream.hthr` (33T→101T) are expanded for arbitrary `k`-byte words, but omit those 5 concrete `u32`/`u64` bridge lemmas needed by native SHA-256.
  - Searches on master: `Sha2::spelled_update|Sha2::length_words|Sha2::length_spelled|Sha2::fill_of_count|be_bytes_word` → **0 hits**.
- **Who used it:** `sha2_stream` 3 files (incl. `lib/native/crypto/sha256_stream_agreement.hthr`).
- **Why it matters:** Needed to connect the general `sha2_stream` spec back to concrete 32/64-bit native SHA-256 implementations (`LIB-C13`).
- **How to get it back:** Port the 5 lemmas to `lib/std/crypto/sha2_stream.hthr` (small).
- **How sure:** Certain.

### `LIB-B12` — `std/parser/` → `std/parse/` downgraded `Consumes`/`Sound` from `class` to `struct` & dropped `README.md`
- **Class:** **C** *(confirmed in opponent pass)*
- **Area:** 4 (Library — `std/parser`)
- **What you could do before:** `lib/std/parser/contracts.hthr:15,36` defined `class Consumes` and `class Sound` (enabling automatic typeclass synthesis across parser combinators), plus `std/parser/README.md` (71L).
- **What happens today:** All 7 `.hthr` files are ported and expanded (`47T → 61T`), but `lib/std/parse/contracts.hthr:13,31` defines plain `struct Consumes` and `struct Sound` (0 `inst fn`s), and `README.md` is absent.
  - Searches on master: `class Consumes|class Sound|inst fn.*Consumes|std/parse/README` → **0 hits**.
- **Who used it:** Parser combinator authors.
- **Why it matters:** Callers must thread `Consumes`/`Sound` witnesses manually instead of via instance search.
- **How to get it back:** Switch `struct` back to `class` + add `inst fn`s in `lib/std/parse/contracts.hthr` (small).
- **How sure:** Certain.

### `LIB-B13` — 28 ported `std/tactic/` engine modules are NOT wired to live `by`
- **Class:** **C** *(28 engine files + `tactics.hthr` confirmed in opponent pass; `std/tactic/ring.hthr` DISPROVED & reclassified `C -> E/OK` because `crates/elab-v2-arena/src/tactics/relation.rs:13,54` wires `lib/std/tactic/arith/ring.hthr` directly into live `by ring`!)*
- **Area:** 4 (Library — `std/tactic`)
- **What you could do before:** Live Heather tactics invoked via `by` (`norm_num`, `sets`, `mono`, `wlog`, `hgrind_core`, `cutsat`, `simp`, `cdcl`/`lrat`, `proof_context`, `quotation`, `reflect_kit`).
- **What happens today:** Grep across `crates/elab-v2-arena/src/` confirms **only 4 parts** of `lib/std/tactic/` connect to live `by`: `sat/bool_taut.hthr` (`registrations.rs:60`), `bv_decide.hthr` + `bv/*` (`tactics/bv.rs:204`), `ground.hthr` (`tactics/ground.rs:327`), and `arith/ring.hthr` (`tactics/relation.rs:13`). Zero `register tactic` statements exist in `lib/`. All other 28 ported files (`cutsat/{cert,diag,solver}`, `norm_num`, `dag_grind`, `egraph_conflict`, `forest_cc*`, `hgrind_core`, `incremental_grind*`, `set_tactic`, `simp*`, `mono*`, `proof_context`, `quotation`, `reflect_kit`, `same`, `wlog`, `cdcl*`, `lrat`) are standalone un-wired libraries, and several shrunk heavily (`set_tactic` 1,809L→341L, `mono` 924L→474L, `incremental_grind_complete` 322L→57L). Confirmed by `lib/std/tactic/README.md:127-152` ("Five blockers for the 117-file cutover"). *(Meanwhile 9 legacy tactic files — `omega`, `linarith`, `bitvec_omega`, `bitblast`, `bv_decide`, `bv_cdcl`, `bv_normalize`, `reflect_bitvec`, `ring` — are replaced by working K1 counterparts, Class **E**.)*
  - Searches on master: `register tactic` in `lib/` → 0 hits; `"norm_num"|"sets"|"mono"|"wlog"|"cs_grind"` → 0 hits.
- **Who used it:** `hgrind_core` **45** files, `tactics` **36**, `reflect_kit` **28**, `proof_context` **23**, `lrat` **22**, `set_tactic` **18**, `tactic_same` **14**, `quotation` **12**, `simp_laws`/`forest_cc`/`incremental_grind` **11** each.
- **Why it matters:** Live `by norm_num`, `by sets`, `by mono`, and `by wlog` do not exist, and the proved Heather `cutsat`/`hgrind`/`lrat` engines sit unused on disk.
- **How to get it back:** Resolve the 5 blockers in `lib/std/tactic/README.md:127-152` (medium–large).
- **How sure:** Certain.

### `LIB-B14` — Programmable `Tac<A>` metaprogramming (`tactic.hthr`) gutted (`C`), `derive.hthr` partially replaced (`C`), and 4 `Tac` protocol modules dropped (`A`)
- **Class:** **C** (`tactic.hthr`, `derive.hthr` — `derive.hthr` reclassified `A -> C` in opponent pass!) + **A** (`snapshot_query`, `reflect`, `fact_request`, `relation_context`)
- **Area:** 4 (Library — `std/tactic`)
- **What you could do before:** `tactic.hthr` (2,232L, 339D, **261 importers**) provided programmable `Tac<A>` (`goal`, `locals`, `defeq`, `as_type`, `holes`, `focus`, `Snapshot`/`View`/`Spine`, `Decl` emission); `derive.hthr` (1,078L, 100D, **62 importers**) provided `generate decidable`, `decidable_eq`, `ext`, `injectivity`; plus `snapshot_query.hthr` (12 imp), `reflect.hthr` (4 imp), `fact_request.hthr` (4 imp), `relation_context.hthr`.
- **What happens today:**
  - `tactic.hthr` was reduced to an 85L / 9-request standalone stub (`lib/std/tactic/core/requests.hthr`) with no interpreter (`lib/std/tactic/README.md:132-146`).
  - `derive.hthr` is **partly live** via `crates/k1-derive/src/lib.rs:307,324` + `crates/elab-v2-arena/src/derive_wire.rs:14-31,97-137`, which implement live `generate decidable_eq(T)` and `generate ext(T)`. Still missing: `generate decidable(P)`, `generate injectivity`, and `decidable_eq` for dependent/indexed/mutual fields (`crates/k1-derive/README.md:53-60`; REDESIGN decision at `docs/kernel/k1-language-cut-list.md:58,108,131-132`).
  - The 4 protocol modules (`snapshot_query`, `reflect`, `fact_request`, `relation_context`) are absent.
  - Searches on master: `fn goal\(\) → Tac|derive_decidable\b|derive_injectivity` → **0 hits**; `derive_decidable_eq` → `crates/k1-derive/src/lib.rs:307`.
- **Who used it:** `tactic.hthr` **261** files, `derive.hthr` **62** files, `snapshot_query` 12 files.
- **Why it matters:** Users cannot write custom Heather tactics over goals/locals/snapshots, and `generate decidable(P)` / `injectivity` are unavailable.
- **How to get it back:** Expand `k1-derive` (`decidable(P)`, `injectivity`, dependent fields — small–medium) and expand `TacHost` (`T-17`, large).
- **How sure:** Certain.

### `LIB-B15` — Dropped `hgrind`/`cs_grind` + `cutsat_reify` (7f, `B`), `solver_*` domain automation (17f, `A`), verified CDCL-CC/replay tower (46f, `A`), and `cast`/`interval_tactic`/`norm_num_real` (3f, `A`/`C`)
- **Class:** **B** (`grind`, `hgrind`, `hgrind_{arith,ematch,split}`, `cutsat_{refs,reify}` — 7f, reclassified `A -> B` in opponent pass!) + **A** (17 `solver_*` + 46 `cc_*`/`cdcl_*` + `cast` + `interval_tactic` = 65f) + **C** (`norm_num_real.hthr`)
  - **Decision quote (7f `B`):** `docs/kernel/k1-language-cut-list.md:97,110` (`REDESIGN`): `Do not reimplement hgrind/cutsat/bv_decide inside Rust elab-v2-arena. Keep the tactic host protocol thin so external/Heather-compiled proof producers emit plain K1 wire terms checked by k1-arena.`
- **Area:** 4 (Library — `std/tactic`)
- **What you could do before:** 73 files (~41k LOC):
  1. 7 `hgrind`/`cutsat_reify` files (18,125L: case-splitting, Nelson-Oppen arithmetic, e-matching, live cutsat reification).
  2. 17 `solver_*` domain automation files (11,488L: `solver_laws` **55 imp**, `solver_push_inv` **31 imp**, `solver_induct` **13 imp**, `solver_write` **12 imp**, `solver_auto_path`/`solver_transition` **10 imp** each, `solver_frame` 9, `solver_loop` 7, etc.).
  3. 46 verified CDCL-CC / indexed-CDCL / replay files (`cdcl_grind` **42 imp**, `cc_dag` **33 imp**, `cc_clause` **18 imp**, `cc_sat` **12 imp**, 16 `cdcl_index_*`, 12 `cdcl_replay_*`, etc.).
  4. `cast.hthr` (1,063L, 5 imp), `interval_tactic.hthr` (324L, 2 imp), `norm_num_real.hthr` (187L, 15T — only un-wired `norm_num_real_sides` survives in `arith/norm_num.hthr:236`, losing all 15 real soundness proofs).
- **What happens today:** Absent from master `lib/` (K1 has Rust built-in `by ground`, simpler `by grind`, and carrier `by cutsat`).
  - Searches on master: `solver_push_inv|solver_induct|hgrind_split|hgrind_ematch|hgrind_arith|cdcl_grind|cutsat_reify` → **0 hits**; `solver_auto_path|interval_tactic` → only 3 test lines in `k1-corpus/wave5`.
- **Who used it:** `solver_laws` **55** files, `cdcl_grind` **42**, `cc_dag` **33**, `solver_push_inv` **31**, `cc_clause` **18**, `solver_induct` **13**.
- **Why it matters:** Major loss of domain-specific proof automation (invariant push, induction, frame/transition solvers, real interval/cast tactics) and SMT-grade `hgrind`.
- **How to get it back:** Compile `std/tactic` engines as Heather proof producers once `lib/native/` reaches Stage 3 (`compiler-design.md:1071-1079`, large); port `cast`/`interval_tactic` independently (medium).
- **How sure:** Certain.

---

## Part 3: Systems (`std/{arch,machine,os}`), `lib/c0`, `lib/lang`, `lib/native`, `lib/kernel_model` (`LIB-C01`–`LIB-C17`, 699 Files)

### `LIB-C01` — `lib/std/arch/x86_64/` → `lib/std/sys/arch/x86_64/`: slated for retirement in favor of Rattle `lib/x86/` (`D`), currently gutted (1,101 → 323 theorems) while `std/sys/os/linux/x86_64` still imports it (`C`)
- **Class:** **D,C** *(reclassified `C -> D,C` in opponent pass; sub-claim that `lib/x86/` doesn't replace `std/sys/arch/` disproved!)*
  - **Decision quote:** `docs/native/rattle-x86-model-design.md:13-14`: `Replace Heather's x86-64 model with Rattle's, whole. Do not carve out a simple subset.` And `:252` Step 8: `Retire lib/std/sys's x86 model and the 16 GCC-matched kernels | nothing imports them`.
- **Area:** 4 (Library — `std/arch`)
- **What you could do before:** 39 files (`26,213L / 1,101T`, **503 importers** across legacy `lib/`) proving ISA, decoder completeness, `Prog::shorten_laid_out`, stack/memory/asm runs (`x86_64_stack_runs` 137T, `memory_contract` 136T, `asm_runs` 56T), `Site::sysv_enter`, and `walk_by`.
- **What happens today:** `lib/x86/` (513 files, `101,869L`, `4,925T`) + `lib/native/machine/` (22 files, `561T`) replace ISA/decode/thread/frame/SysV proofs for the new compiler (`compiler-design.md:992`: *"No special tactic was needed"*). However, `lib/std/sys/arch/` (41 files, `9,058L`, `323T`) dropped 778 theorems (`lib/std/sys/arch/README.md:40-62,124`) while **6 files in `lib/std/sys/os/linux/x86_64/` still import it**.
  - Searches on master: `Site::sysv_enter`, `Prog::shorten_laid_out` → 0 hits; `walk_by` → 0 in `lib/`; `std::sys::arch` → 25 files (incl. 6 in `std/sys/os/linux/x86_64/`).
- **Who used it:** **503** importers at legacy tag (`x86_64` 297, `x86_64_asm_runs` 209, `x86_64_stack_runs` 121).
- **Why it matters:** Until `std/sys/os/linux/x86_64/` migrates onto `lib/x86/`, it rests on a gutted transitional ISA model.
- **How to get it back:** Migrate `std/sys/os/linux/x86_64/` onto `lib/x86/` and retire `std/sys/arch/` per `rattle-x86-model-design.md:252` (large).
- **How sure:** Certain.

### `LIB-C02` — `lib/std/machine/laid.hthr` → `lib/std/sys/machine/laid.hthr`: `laid record` declaration generator & flexible-array derivation dropped
- **Class:** **C** (13/14 `std/machine/` files intact or expanded `557D/327T → 712D/458T`; only `laid.hthr` downgraded; typed `generate` planned in `k1-language-cut-list.md:45,117-120`) *(confirmed in opponent pass)*
- **Area:** 4 (Library — `std/machine`)
- **What you could do before:** `laid.hthr` (590L, 34D, **29 importers**) implemented `laid record T { ... }` / `generate laid("T")` with `endian`, `codecs`, nested records, and trailing variable-size arrays (`[u64; n.toNat()]`).
- **What happens today:** `lib/std/sys/machine/laid.hthr:1-4` (93L, 13D): *"K1 has no declaration-producing tactic, so the schema is a typed value."* Callers must hand-write `laid_first`/`laid_extend` chains and bijection proofs (`syntax-v2/src/parser.rs:621` still parses `laid(...) struct`, but `elab-v2-arena` and `k1-derive` do not elaborate it).
  - Searches on master: `laid record` in `lib/`, `LaidLib|LaidParams` → **0 hits**.
- **Who used it:** **29** importers at legacy tag.
- **Why it matters:** Byte-laid binary structs require verbose manual pair-nesting and bijection proofs per type.
- **How to get it back:** Add a typed `k1-derive` generator for `laid` structs (medium).
- **How sure:** Certain.

### `LIB-C03` — `lib/std/os/linux/` → `lib/std/sys/os/linux/`: 9 of 18 Linux x86-64 files lost ~50% of theorems (`220T → 111T`) and `linux.hthr` omits `elf64::load`
- **Class:** **C** *(confirmed verbatim in opponent pass; `compiler-design.md` roadmap ref fixed to `:1038-1047`)*
- **Area:** 4 (Library — `std/os`)
- **What you could do before:** 18 files (`6,627L / 264T`, **285 importers**); 8 non-x86/entry files are intact or expanded (`world_co` 8T→37T, `world_while` 1T→12T), while 9 `linux_x86_64_*` files proved 220 theorems for ELF residency, syscall I/O (`38T`), simulation (`44T`), determinism (`25T`), stack-probe execution (`stack_touches_run`), and WP rules (`21T`).
- **What happens today:** Those 9 files in `lib/std/sys/os/linux/x86_64/` total `111T` (`io` 38→8, `sim` 44→19, `image` 39→20, `determinism` 25→12, `wp` 21→14, `sim_co` 16→6, `sim_paid` 19→10, `byte_memory` 9→5; `stack_growth` 9→17 but lost `stack_touches_run`/`stack_touch_code`/`stack_byte_{writable,outside}`). `lib/std/sys/os/linux.hthr:1-14` omits `elf64::load` (exported only by `linux/base.hthr:8`).
  - Searches on master: `stack_touches_run` → 0 hits; `elf64::load` → `linux/base.hthr` only.
- **Who used it:** **285** importers at legacy tag (`linux_x86_64_io` 34, `linux_x86_64_sim` 22).
- **Why it matters:** Blocks end-to-end verified Linux executable proofs until the modular Unix/Rattle OS model (`compiler-design.md:1038-1047`) replaces it.
- **How to get it back:** Re-export `elf64::load` in `linux.hthr` (trivial) and migrate OS proofs onto Rattle `x86-user` (medium–large).
- **How sure:** Certain.

### `LIB-C04` — Promoted `lib/c0/` (21 of 74 legacy files): 12 core files intact, 9 key soundness files downgraded to abstract uninstantiated shells
- **Class:** **C** *(confirmed in opponent pass; `lib/c0/README.md` line refs fixed to `:15-18`, `:131-135`, `:144-145`, `:227`)*
- **Area:** 4 (Library — `lib/c0`)
- **What you could do before:** Those 9 files (`k0_fund_main`, `k0_uniqueness`, `k0_5_{arena,dag,whnf,check,conv_sound,elf,check_sound}`) instantiated concrete K0 domain/LR models and proved byte-level x86-64 soundness of the K0.5 ELF checker.
- **What happens today:** `lib/c0/README.md:15-18,131-135,144-145,227` explicitly notes *"No global inhabitants of those interfaces are supplied"*, *"A concrete model for those inputs remains outside this root"*, and *"The contracts do not establish native compiler correctness."* Zero other files in `lib/` instantiate `FundModel` or `FundLaws`.
- **Who used it:** Internal 74-file `lib/c0/` corpus (71 internal importers).
- **Why it matters:** `lib/c0/` serves cleanly as a K1 benchmark/regression suite, but no longer provides an instantiated consistency or native-ELF soundness proof inside Heather.
- **How to get it back:** Close K1 soundness in `lean/k1/` and `lib/k1/` per `k1-cutover-plan.md:26` (large).
- **How sure:** Certain.

### `LIB-C05` — Unported `lib/c0/` K0 DeLaM metatheory (23 files, 53,665L, 1,773T) retired on purpose
- **Class:** **D** *(confirmed in opponent pass)*
  - **Decision quote:** `docs/kernel/k1-cutover-plan.md:26`: `Tier 3 — Self-Hosting & Native (RETARGET): lib/c0 (74 files, 174k LOC)... Keep full/c0 evolving into K1-in-K1 (selfcheck/ + verified native backend) and grow k1-owned + k1-codegen directly on K1 instead of carrying legacy DeLaM/W-type proofs.`
- **Area:** 4 (Library — `lib/c0`)
- **What you could do before:** 23 Heather files proved K0 domain/LR/fundamental soundness inside Heather (`k0_domain_*`, `k0_fund_*`, `k0_lr_*`, `k0_alg`, `k0_red_sound`, `k0_regularity`, `k0_sort_valid`, `k0_w_step`).
- **What happens today:** Absent from `lib/`; K1 metatheory lives in Lean 4 (`lean/k1/`) and K0 metatheory remains in `crates/core-kernel/lean/`. (`lib/k1/kernel/laws.hthr` has 51 structural lemmas; `lib/k1/README.md:54` notes full semantic soundness remains open.)
- **Who used it:** Internal `lib/c0/` (`k0_domain_tok` 18 importers).
- **Why it matters:** Deliberate trade-off to avoid maintaining legacy W-type K0 proofs in K1.
- **How to get it back:** Leave; complete K1 semantic soundness in `lean/k1/` and later `lib/k1/kernel/laws.hthr`.
- **How sure:** Certain.

### `LIB-C06` — Unported `lib/c0/` verified C0 compiler (9f, 479T) and K0.5 bare-metal ELF checker soundness (21f, 1,725T)
- **Class:** **D,B** *(confirmed in opponent pass; `compiler-design.md` line fixed to `:1185`)*
  - **Decision quotes:** `docs/kernel/k1-cutover-plan.md:26` (retires C0/K0.5: **D**); `lib/k1/README.md:148-157` Rung 2 & `docs/native/compiler-design.md:1185` Part H *"the compiler compiles the compiler"* (rebuilds native self-hosting K1 checker: **B**).
- **Area:** 4 (Library — `lib/c0`)
- **What you could do before:** 9 `c0*.hthr` files implemented a verified imperative C0 compiler; 21 `k0_5_*` files (`k0_5_core_sound` 22,352L) proved x86-64 machine-code soundness of the standalone K0.5 ELF proof checker.
- **What happens today:** Absent from `lib/`; `lib/k1/` (23 `.hthr` + `README.md`, 669D, 157T) is an executable Rung-1 checker without x86-64 ELF compilation or machine-code soundness proofs yet.
- **Who used it:** Internal `lib/c0/` bootstrap chain (`k0_5_core_sound` 15 importers).
- **Why it matters:** Heather currently has no bare-metal verified x86-64 proof-checker ELF on K1 comparable to K0.5.
- **How to get it back:** Complete `lib/k1/` Rung 2 + `lib/native/` Parts D–H (large; on roadmap).
- **How sure:** Certain.

### `LIB-C07` — `lib/lang/lexer/` (28 files, 6,423L, 239T) shrunk to 144L/6T stub in `lib/k1/syntax/lexer.hthr`
- **Class:** **C,B** *(reclassified `C -> C,B` in opponent pass; corrected that general DFA longest-match proofs DO survive in `lib/std/text/regex/longest.hthr:5-192`, and `lib/lang/` was triaged Tier 3 `RETARGET` in `k1-cutover-plan.md:26` + `docs/kernel/k1-self-hosting-plan.md:22-56`)*
- **Area:** 4 (Library — `lib/lang/lexer`)
- **What you could do before:** 28 files (`lexer_scan` 1,362L, `lexer_inversion`, `lexer_escape`, `lexer_literal`, 10 `lexer_numeral_*`/`lexer_scanned_*` files, 5 `lexer_slot_*` files; **40 importers**) proved byte-level Heather scanner inversion, escape/numeral/radix/exponent decoding, and UTF-8 slot (`·`) proofs.
- **What happens today:** `lib/k1/syntax/lexer.hthr` (144L, 16D, 6T) + `token.hthr` (102L, 0T) implement a minimal Rung-1 scalar-code tokenizer with zero scanner-inversion, escape, radix/exponent numeral, or UTF-8 slot proofs. (General DFA longest-match proofs remain intact in `lib/std/text/regex/longest.hthr`.)
  - Searches on master: `lexer_inversion|lexer_scan|lexer_numeral` in `lib/` → **0 hits**.
- **Who used it:** **40** importers at legacy tag (`lexer_scan` 28).
- **Why it matters:** Verified Heather lexing is required for self-hosting Rung 2 (`k1-self-hosting-plan.md:22-56`).
- **How to get it back:** Port the pure automaton, numeral/escape/slot decoders, and inversion proofs from `legacy-final-2026-12:lib/lang/lexer/` onto `lib/k1/syntax/` (medium).
- **How sure:** Certain.

### `LIB-C08` — `lib/lang/ownership/` (144 files, 116,931L, 3,776T): 63 `owned_pin*` retired (`D`), 81 core checker/placement/soundness files rebuilding on `origin/claude/ownership-design` (`F`)
- **Class:** **D** (63 `owned_pin*` files) + **F** (81 core ownership files) *(confirmed in opponent pass; line refs fixed to `compiler-design.md:1111-1112,1223`; branch tip updated to `c4540724e`, merged post-baseline at `15af37c6c` as prototype `examples/compiler-sketch/owning.hthr`)*
  - **Decision quote (`D`):** `docs/native/compiler-design.md:1111-1112,1223`: *"Its roughly sixty `owned_pin_*` files tied code shapes to their source, and §7 replaces them."*
- **Area:** 4 (Library — `lib/lang/ownership`)
- **What you could do before:** 81 core files (`checker`, `checker_diag`, 27 `sound*`, 22 `placement*`, `owned*`) verified Heather's ownership/borrow checker and whole-program soundness; 63 `owned_pin*` files pinned compiled code shapes.
- **What happens today:** Absent on master baseline `39bdada87` (`CLAUDE.md:155-157`); `origin/claude/ownership-design` (`c4540724e`, 2026-12-23) adds `docs/language/ownership-k1-design.md` (488L) + `examples/compiler-sketch/owning.hthr` (2,546L).
- **Who used it:** **307** importers at legacy tag (`checker` 49).
- **Why it matters:** Blocks safe in-place buffer mutation (`sort`, hash tables, growable `Vec`) in the new K1 compiler.
- **How to get it back:** Promote `owning.hthr` into `lib/native/` per Part E of `compiler-design.md` (large; in flight).
- **How sure:** Certain.

### `LIB-C09` — `lib/lang/facts/` (6 files, 1,411L, 46T): on-demand fact producers rebuilding on `origin/claude/optimizer`
- **Class:** **F** *(confirmed in opponent pass; line refs fixed to `compiler-design.md:519-534,1105-1108`; branch tip updated to `74bc518a6`)*
- **Area:** 4 (Library — `lib/lang/facts`)
- **What you could do before:** 6 files (`checked_reads`, `copy`, `in_bounds`, `read_facts`, `unique`, `write_facts`) discovered `InBounds`/`Unique`/`Copy` facts on demand.
- **What happens today:** Absent on master; `origin/claude/optimizer` (`74bc518a6`) adds `lib/native/optimize/{ask,find}.hthr` (279L + 236L).
- **Who used it:** **9** importers at legacy tag.
- **Why it matters:** Feeds bounds-check elimination and optimizer rewrites.
- **How to get it back:** Land `origin/claude/optimizer` (`74bc518a6`, in flight).
- **How sure:** Certain.

### `LIB-C10` — `lib/lang/` root staged metaprogramming (`subtype`, `subtype_code`, `vec_code` — 3 files) retired on purpose
- **Class:** **D** *(confirmed in opponent pass; 4th root file `list_algos.hthr` is intact in `std/data/vec/sorting.hthr`)*
  - **Decision quote:** `docs/kernel/k1-language-cut-list.md:59` (`DROP`: `Dollar quotation / splices ... CodeBlock, CodeMatch, CodeBind`).
- **Area:** 4 (Library — `lib/lang`)
- **What you could do before:** 2-level staged `meta fn` / `code { ... }` / `emit_code`.
- **What happens today:** Intentionally absent (`0` hits in `lib/`).
- **Who used it:** 2 importers at legacy tag.
- **Why it matters:** Intentional K1 simplification.
- **How to get it back:** Leave.
- **How sure:** Certain.

### `LIB-C11` — Legacy dual-IR native compiler (`function_ir` 64f, `bytes_level` 167f, root 48f = 279 files, 175,888L, 5,476T) retired (`D`), while K1 `lib/native/` still lacks optimizer (`F`), calls/tables/bitcnt/ELF (`C/B/F`), and static tools (`B`)
- **Class:** **D** (retiring legacy 2-IR stack) + **C / B / F** (remaining K1 `lib/native/` gaps) *(confirmed in opponent pass; line refs fixed to `compiler-design.md:38-41,821-831,1058,1175-1186,1220-1225`; branch tips updated to `optimizer@74bc518a6` [16f, 4,469L] & `machine-code@f56709cdd` [19f])*
  - **Decision quotes:** `docs/native/compiler-design.md:38-41,1220-1225` (leave behind two front ends, two IRs, 16 C calling-adapter files, MB-scale certificates).
- **Area:** 4 (Library — `lib/native`)
- **What you could do before:** Compiled multi-function and effectful programs to static ELF64 Linux executables (`native_cat`, `native_tools`, `stream_filter`), with cross-function calls, constant tables, `popcnt`/`lzcnt`/`tzcnt`, >6-arg SysV ABI, and LICM/DCE/inlining/rewrite passes.
- **What happens today:** Master `lib/native/` (46 files, `11,296L / 845T`) + `lib/x86/` (513 files, `4,925T`) proves *every* run (stronger than legacy) for single routines (`sum`, `memchr`, `memcmp`, `memcpy`, `lower_bound`, division), **but** on master: (1) no optimizer (`compiler-design.md:14`; rebuilding on `origin/claude/optimizer` `74bc518a6`), (2) backend refuses 12 of 69 examples (`compiler-design.md:821-831`: calls, bitcnt, constant tables, >6 args, double-loop buffer reads like `sort`), and (3) no `.o`/ELF emission or static Linux tools yet (`compiler-design.md:1058,1175-1186`).
- **Who used it:** `function_ir` **495** importers, `bytes_level` **324**, `native/` root **82**.
- **Why it matters:** The new compiler architecture is much cleaner and proves total execution, but cannot yet emit `.o`/ELF files, optimize, or compile multi-function programs on master.
- **How to get it back:** Land `origin/claude/optimizer` + `origin/claude/machine-code`, then complete Parts C, D, G (large; active).
- **How sure:** Certain.

### `LIB-C12` — `lib/native/runtime/` (47 files, 50,750L, 1,237T): `runtime fn`/`rt_*` retired (`D`, 34f), verified native `arena` & `word_map` containers deferred to Part E (`B`, 13f)
- **Class:** **D** (34 `rt_*`/`runtime*` files) + **B** (13 `arena*`/`word_map*`/`stored*` container files) *(confirmed in opponent pass; line refs fixed to `CLAUDE.md:155-157`, `compiler-design.md:38-41,1121,1182`)*
- **Area:** 4 (Library — `lib/native/runtime`)
- **What you could do before:** `runtime fn` effectful IO/file/process programs (34f) plus verified handle-based bump arenas and flat word hash maps (13f, `5,013L / 291T`).
- **What happens today:** Absent from `lib/` (`0` hits for `word_map|arena_handle_paths|rt_io_bridge`). Part E (`compiler-design.md:1182`) plans growable `Vec` and hash table.
- **Who used it:** **169** importers at legacy tag.
- **Why it matters:** Dropping `runtime fn` is intentional; verified native bump arenas and flat word maps remain unbuilt until Part E.
- **How to get it back:** Rebuild native `arena`/`word_map` over K1 `lib/native/` + Part E ownership (medium–large).
- **How sure:** Certain.

### `LIB-C13` — `lib/native/crypto/` (13 files, 2,088L, 101T): verified native x86-64 SHA-256/512 implementations & FIPS 180-4 agreement proofs deferred to Part D/E
- **Class:** **B** *(confirmed in opponent pass; line ref fixed to `compiler-design.md:1190`)*
  - **Decision quote:** `docs/native/compiler-design.md:1190`: *"The programs that decide it: `sum`, `memchr`, CRC-32 with its table, an in-place sort, a hash table lookup, and SHA-256."*
- **Area:** 4 (Library — `lib/native/crypto`)
- **What you could do before:** Compiled streaming SHA-256 (and SHA-512 round) to verified x86-64 with `sha256_agreement` and `sha256_stream_agreement` against FIPS 180-4.
- **What happens today:** Master `lib/std/crypto/{sha2,sha2_stream}.hthr` (2f, `790L / 120T`) has only the pure specification; zero native SHA-256 implementations or agreement proofs exist (`0` hits for `sha256_agreement|sha256_compression|sha512_round`).
- **Who used it:** **22** importers at legacy tag.
- **Why it matters:** Flagship verified-cryptography benchmark currently absent on master.
- **How to get it back:** Compile `std/crypto/sha2` via `lib/native/` once constant tables & calls land in Part D (medium).
- **How sure:** Certain.

### `LIB-C14` — `lib/native/data/` (17 files, 4,357L, 109T): all 17 certified native x86-64 data-structure & polymorphic SoA/arena container kernels missing
- **Class:** **A,B** *(confirmed in opponent pass; `compiler-design.md:1182,1190` covers generic sort/hash/buffer in Part E, while the remaining 14+ specialized native DS kernels have no explicit K1 rebuild plan)*
- **Area:** 4 (Library — `lib/native/data`)
- **What you could do before:** 17 certified native x86-64 container kernels (`eytzinger`, `fenwick`, `indexed_heap`, `sparse`, `static_btree`, `swiss`, `robin_hood`, `xor_filter`, `slot_map`, `segtree`, `ring_buffer`, `bit_tree`, `poly_{arena,soa,data,}_containers`, `linked_abi_demo`).
- **What happens today:** Zero native x86-64 data-structure kernels in `lib/native/` (`0` hits for `eytzinger_native|fenwick_native|swiss_native|poly_soa_containers`; `k1-owned` has only 16 simple slice loops).
- **Who used it:** **34** importers in `_tests/`.
- **Why it matters:** Drops the entire drop-in `.o` verified container showcase.
- **How to get it back:** Re-compile `std/data/` structures via `lib/native/` after Parts C–E land (large).
- **How sure:** Certain.

### `LIB-C15` — `lib/native/perf/` (9 files, 11,772L, 284T): constant-time taint/leakage verification (`5,987L`) and L1/L2 cache-line/MLP proofs (`4,965L`) lost with NO K1 plan (`A`); `x86_64_cost.hthr` deferred (`B`)
- **Class:** **A** (8 files, `10,952L / 486D / 271T`) + **B** (`x86_64_cost.hthr`, `820L / 13T`) *(confirmed in opponent pass after exhaustive grep across `docs/`, `issues/`, `work/`, and all post-cutover commits; `compiler-design.md` line ref fixed to `:617-619,1181,1216`)*
  - **Decision quote (`B` for `x86_64_cost.hthr` ONLY):** `docs/native/compiler-design.md:617-619`: *"The earlier processor model comes back (agreed). It described ports, latencies and dependencies for real processors, and it was good. It returns as one such model as soon as part D gives it instructions to look at (§16)."*
- **Area:** 4 (Library — `lib/native/perf`)
- **What you could do before:** `bytes_level_ct.hthr` (3,465L) and `x86_64_ct.hthr` (2,522L) proved constant-time side-channel / secret-taint / branchless execution at IR and x86-64 levels; `perf_trace`, `bytes_level_trace`, `{ds,sparse,eytzinger}_cache_proofs`, and `speculative_mlp_proofs` (4,965L) proved formal cache-line, working-set, and MLP bounds; `x86_64_cost.hthr` defined `CoreProfile`.
- **What happens today:** All 9 files are deleted (`0` hits in `lib/`). Post-cutover `docs/native/rattle-x86-model-design.md:71` notes Rattle *"says nothing about timing, caches or other side channels"*, and `docs/native/compiler-design.md` has **0** mentions of constant-time, taint, leakage, cache-line, or MLP proofs.
- **Who used it:** **10** importers at legacy tag.
- **Why it matters:** Nearly 11,000 lines of formal cryptographic side-channel security (constant-time checking) and formal microarchitectural cache/MLP proofs vanished without even a roadmap entry.
- **How to get it back:** Add a constant-time observer/taint pass over `lib/native/machine/flow.hthr` / `lib/x86/Thread` and port `perf_trace` + cache proofs alongside `x86_64_cost` in Part D (large).
- **How sure:** Certain.

### `LIB-C16` — `lib/native/solver/` (3 files, 7,067L, 116T): certified native `cc_native`/`cutsat_native` planned for Stage 3 (`B`), `snapshot_native` retired (`D`)
- **Class:** **B** (`cc_native.hthr`, `cutsat_native.hthr`) + **D** (`snapshot_native.hthr`) *(reclassified `A -> B/D` in opponent pass)*
  - **Decision quotes (`B`):** `docs/kernel/k1-language-cut-list.md:83` (Heather-compiled proof producers) and `docs/native/compiler-design.md:1071-1072,1079` (Stage 3: *"It compiles programs, tactics, and a faster kernel written in Heather"*).
  - **Decision quote (`D` for `snapshot_native.hthr`):** Legacy `snapshot_native.hthr:150-156` is an `owned_pin` DFS over the retired legacy `Tac` snapshot engine (`compiler-design.md:1111,1223`).
- **Area:** 4 (Library — `lib/native/solver`)
- **What you could do before:** Compiled verified x86-64 Congruence Closure (`2,471L`) and CutSat (`4,440L`) proof-producing solvers.
- **What happens today:** Pure Heather CutSat/CC live in `lib/std/tactic/`, and Rust `crates/k1-omega` / `crates/sat` execute untrusted search, while Heather-compiled native solvers await Stage 3.
- **Who used it:** 3 test importers at legacy tag.
- **Why it matters:** Needed for self-hosted K1 proof automation without Rust.
- **How to get it back:** Compile `lib/std/tactic/{arith/cutsat/solver,cc/hgrind_core}.hthr` once `lib/native/` reaches Stage 3 (medium–large).
- **How sure:** Certain.

### `LIB-C17` — `lib/kernel_model/` + `lib/kernel_model.hthr` (4 files, 1,937L, 109T) retired with `crates/kernel`
- **Class:** **D** *(reclassified `D` + `D,A` → pure `D` in opponent pass; `CoTree::rec`/`rec_sound` are intact in `lib/std/codata/coitree/rec.hthr:46,599,739` and `whnf.hthr` reduced the retired `crates/kernel` `Tm`/`NRun` AST)*
  - **Decision quotes:** `docs/kernel/k1-cutover-plan.md:65` & `docs/native/rattle-x86-model-design.md:114-126` (*"What the old kernel did, and why not to copy it"*).
- **Area:** 4 (Library — `lib/kernel_model`)
- **What you could do before:** Proved soundness of `crates/kernel/src/eval/{probe.rs,runs.rs}` (`Tm::whnf_inst`, `fold_affine`, `fold_sync`) and fuel-free WHNF over that AST.
- **What happens today:** Retired cleanly along with `crates/kernel` (`k1` and `k1-arena` have no `fold_affine`/`fold_sync`). Missing `partial fn` surface sugar is already tracked in Area 1 (`L-25`).
- **Who used it:** Self-contained 4-file package.
- **Why it matters:** Clean retirement of legacy kernel model code.
- **How to get it back:** Leave.
- **How sure:** Certain.

---

## Opponent Pass Record (All 3 Slices Combined)

Three independent adversarial second passes challenged all **48** draft findings across all `1,053` library files:
- **Removed:** **1** finding — `LIB-A11` (`rounds_mono` weakening disproved by unweakened `rounds_le`/`nearest_even_mono` in `lib/std/float/round/real.hthr:401-451`).
- **Reclassified:** **17** findings + **9** systemic ledger taxonomy fixes (`B -> E` in 4B):
  - **4A (9 reclassified):** `LIB-A01`, `A03`–`A06`, `A08`, `A09` (`A -> C` because partial counterpart files exist on master), `LIB-A02` (`A -> B/C` per `issues/one-algebra-hierarchy.md:17-19`), `LIB-A15` (`C -> E` per `7d431d18f`).
  - **4B (4 reclassified + 9 ledger `B -> E`):** `LIB-B10` (`regex/{native,matcher}` `A -> B` per `compiler-design.md:1141-1149`), `LIB-B13` (`ring.hthr` `C -> E/OK` because `tactics/relation.rs:13` wires `arith/ring.hthr` live to `by ring`), `LIB-B14` (`derive.hthr` `A -> C` because `k1-derive` already implements live `generate decidable_eq`/`ext`), `LIB-B15` (7 `hgrind`/`cutsat` files `A -> B` per `k1-language-cut-list.md:97,110`), plus 9 replaced files (`bitvec_loop` + 8 bitvec/arith/bv tactics) normalized `B -> E`.
  - **4C (4 reclassified):** `LIB-C01` (`C -> D,C` per `rattle-x86-model-design.md:13-14,252`), `LIB-C07` (`C -> C,B` per `k1-cutover-plan.md:26` & `k1-self-hosting-plan.md:22-56`), `LIB-C16` (`A -> B/D` per `k1-language-cut-list.md:83` & `compiler-design.md:1071-1079`), `LIB-C17` (`D,A -> D`).
- **Sub-claims disproved / corrected:** **19** across the 3 slices (`5` in 4A, `10` in 4B, `4` in 4C), including exact `39bdada87` line-number fixes in `compiler-design.md` and `lib/c0/README.md`, and verification that both `lib/std/itree/itree_{state,trace}.hthr` are 100% intact.
- **Confirmed:** **30** findings (`6` in 4A, `11` in 4B, `13` in 4C).
