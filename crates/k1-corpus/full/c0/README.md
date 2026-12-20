# K0 and checked arenas on K1

The source baseline is `b9a3679f3`. Seven full legacy files contribute 288
declarations. One additional transport lemma brings the total to 289. The test
checks all headers in the eight source files against parsed K1 items, consuming
each target once by module, name and kind. The only kind change beyond record
syntax is `K0Reduces`, whose existential witness and proof form a dependent
struct. All names are unchanged. No constructor, generated projection, local
helper or benchmark contributes an extra declaration.

| Legacy file in lib/c0 | Mapped | Theorems | Legacy lines |
|---|---:|---:|---:|
| k0_spec.hthr | 158/158 | 47 | 2356 |
| k0_exec.hthr | 40/40 | 30 | 823 |
| k0_batch.hthr | 34/34 | 27 | 803 |
| k0_lift.hthr | 19/19 | 19 | 253 |
| k0_scope.hthr | 15/15 | 12 | 250 |
| k0_subst.hthr | 13/13 | 13 | 239 |
| k0_primitive_levels.hthr | 9/9 | 8 | 139 |
| k0_transport.hthr | 1/6 | 1 | 79 |

## Reading the port

All declarations of each full file participate in one project. K1 module
boundaries follow the proof dependencies. In particular, using one traversal
for lift and substitution moves traversal ahead of several specification
definitions. The exact cross-file map lives in `tests/full_c0.rs`.

* `k0_spec` defines all 40 constructors, loose-variable bounds and environment
  slots. `k0_batch` provides the common traversal, composition, rebasing and
  scope-preservation proofs. Its constructor lemmas keep the large induction
  within the elaborator's depth and fuel limits.
* `k0_lift` and `k0_subst` reduce the commutation proofs to variable cases.
  K1 reduces addition on the left argument, so binder counts go on the left.
  Zero lift is propositional. The finite-tree substitution proof uses explicit
  endpoints at the expanded eliminator to avoid a depth error in unification.
* `judgments` defines the full typing and equality rules, validity and step-free
  judgments. Large rule premises have names so each map can reuse exactly the
  same type. `k0_primitive_levels` follows conversions and rules out overflow.
  The word maximum is the result of 64 iterations of doubling and adding one.
* `k0_exec` implements head reduction and its closure. `K0SoundnessMeta` is a
  record of hypotheses as in the original. No global inhabitant is postulated.
  `k0_scope` maps all judgment steps, proves monotonicity and prefix extension,
  and derives closure of well-typed environments.
* `rules` provides the step-free introduction rules, all four tag buckets,
  node, declaration and environment decoding, and the identity typing, beta and
  decode examples. `environment` checks levels and proves strict extension
  properties using one predicate over slots and their preceding prefixes.
* `spines` implements simultaneous substitution by processing the outer
  arguments under the head binder before removing it. Its variable action is
  the specialization to a variable. This changes the cost model from one
  traversal to repeated substitutions. The snoc, cancellation and multi-beta
  statements are proved for arbitrary spines.
* `entry` contains executable clients. The interner uses structural comparison
  of tag and two child indices, including a duplicate lookup and reversed
  children. The type inference client checks the Nat-domain fragment including
  variables, lambdas, applications, successors and literals. A separate call
  decodes an arena lambda and checks its application. Negative controls cover
  an open term, exhausted fuel on a cycle and an ill-typed argument. Neither
  client earns credit for the machine-code DAG or checker files.

## Verification

Run from the repository root.

```sh
cargo test -p heather-k1-corpus --test full_c0 -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_c0 full_c0_bench -- --ignored --exact --nocapture
```

The regular test elaborates the project, rejects proof holes and axioms,
encodes the reference declarations, calls `heather_k1::wire::replay` and checks
the closed Bool answers with `Env::whnf`. The cache harness links the workspace
module builder outside the timers. It copies sources to a temporary tree and
changes an opaque theorem in each module in turn. Each build must report
exactly that owner, one changed proof hash and unchanged interfaces. Both
kernels verify every build and registry deltas are reloaded from disk.

The release benchmark warms up once and reports column medians over five
samples. Cold means an empty module cache. Warm uses the same source and cache.
The timed edit changes only the proof of `k0_lift_subst`. A fresh Linux process
per phase reads VmHWM in KiB at the end of the timed operation. Build bytes
cover live segment and registry files, excluding stale cache entries. Replay
reads the generated wire file before timing and uses the independent K1 kernel.
Closed evaluations reuse the replayed environment and check each answer after
timing. The test removes temporary artifacts on completion.

### Cloud release run

Medians for 1,092 globals in 12 modules on the post-HT base. The regular
test ran concurrently during warm-up and part of the first sample.

| Phase | Modules rebuilt | ns | VmHWM KiB | Segment bytes | Registry bytes | Wire bytes |
|---|---:|---:|---:|---:|---:|---:|
| Cold | 12 | 37025157794 | 159712 | 1321550 | 122 | — |
| Warm | 0 | 67301440 | 10364 | 1321550 | 122 | — |
| Opaque edit | 1 | 1100544648 | 45832 | 1325668 | 122 | — |
| Independent replay | — | 1274944452 | 7680 | — | — | 539446 |

| Closed call | Answer | Median ns |
|---|---|---:|
| benchSubst | True | 409089 |
| benchScope | True | 138840 |
| benchOpen | False | 56435 |
| benchDag | True | 14466442 |
| benchDecode | True | 393906 |
| benchCycle | False | 311121 |
| benchBatch | True | 394727 |
| benchCheck | True | 277780 |
| benchReject | False | 169246 |

## Remaining source files

Line numbers below refer to the legacy files, with the `.hthr` suffix omitted.
Each row identifies one concrete dependency or proof obligation still needed
for a complete port. These are source-level gaps. No compiler failure is
implied for unattempted files.

The only mapped declaration in `k0_transport` is `k0_eta_cancel_under` at L55.
L13, L19 and L25 need `k0_weaken_at` from `k0_weaken` L960. The Nat step
conversion at L35 uses substitution and context conversion at L49–52. The J
binder proof at L66 uses variable conversion, weakening and substitution at
L72–76. The next kernel work is lookup under insertion and the dependent
typing views. The executable path needs the C0 instruction and memory model,
then the compiler from HCmd to FCmd. The arena validator at L221–227 uses
that compiler and L291–307 proves the SysV return contract. The flat DAG
layout at L47–54 and its execution proof at L504 also require the memory
model. The checker at L38–82 constructs HCmd programs. The ELF header at
L66–94 uses byte vectors.

| File | Legacy use or obligation | Missing dependency or proof |
|---|---:|---|
| `c0` | 42 | The slot assignment returns an x86-64 `Gpr`. The register and instruction semantics are absent. |
| `c0_asm` | 49 | `Stmt` from `c0` (L56) |
| `c0_call` | 383 | `short_forward_nonneg` from `c0_asm` (L223) |
| `c0_func` | 144 | `near_forward_any` from `c0_ir` (L136) |
| `c0_high` | 250 | `FCmd` from `c0_func` (L158) |
| `c0_high_hoare` | 34 | `nat_eqb` from `c0_high` (L336) |
| `c0_high_state` | 43 | `bv64_toNat_ofNat` from `c0_high_hoare` (L48) |
| `c0_ir` | 145 | `near_rel_forward` from `c0_call` (L46) |
| `c0_mem` | 42 | `site_runs_c0_stmt` from `c0_asm` (L48) |
| `k0_5_arena` | 106 | `HExpr` from `c0_high` (L483) |
| `k0_5_arena_sound` | 202 | `set_b0_h` from `k0_5_arena` (L133) |
| `k0_5_check` | 69 | `hc_infer` from `k0_5_conv` (L117) |
| `k0_5_check_env_sound` | 6087 | `ProgAfterCheck` from `k0_5_check_sound` (L46) |
| `k0_5_check_helpers_sound` | 406 | `hc_type_err` from `k0_5_check` (L46) |
| `k0_5_check_hi_a_sound` | 292 | `InferPost` from `k0_5_check_helpers_sound` (L379) |
| `k0_5_check_hi_sound` | 104 | `conv_out_of_lctx_push_pop` from `k0_5_check_hi_a_sound` (L929) |
| `k0_5_check_sound` | 292 | `hstep_infer_hi_body` from `k0_5_check_hi_sound` (L3360) |
| `k0_5_conv` | 37 | `hc_eq` from `k0_5_core` (L78) |
| `k0_5_conv_eq_tm_sound` | 389 | `cc_alloc_node_seq` from `k0_5_conv_helpers_sound` (L4512) |
| `k0_5_conv_helpers_sound` | 131 | `k0_elim_scrut_word` from `k0_5_conv_spec` (L253) |
| `k0_5_conv_neut_hi_sound` | 130 | `cc_if_ok_seq` from `k0_5_conv_neut_sound` (L70) |
| `k0_5_conv_neut_sound` | 401 | `k0_arena_dec_alloc0` from `k0_5_conv_eq_tm_sound` (L517) |
| `k0_5_conv_sound` | 654 | `hstep_eq_neutral_hi_body` from `k0_5_conv_neut_hi_sound` (L3893) |
| `k0_5_conv_spec` | 2875 | `hc_type_err` from `k0_5_check` (L46) |
| `k0_5_core` | 1434 | `hcmd_len_if_le` from `c0_high_state` (L1117) |
| `k0_5_core_sound` | 1617 | `LBL_LOAD_ARENA` from `k0_5_core` (L38) |
| `k0_5_dag` | 113 | `near_rel_forward` from `c0_call` (L46) |
| `k0_5_elf` | 234 | `pack8` from `k0_5_parse` (L66) |
| `k0_5_elf_sound` | 639 | `SpanDisjoint` from `c0_high_hoare` (L1303) |
| `k0_5_parse` | 74 | `HExpr` from `c0_high` (L483) |
| `k0_5_parse_helpers_sound` | 405 | `k0_add10` from `k0_5_sound` (L41) |
| `k0_5_parse_sound` | 1694 | `MemArenaMatch` from `k0_5_sound` (L977) |
| `k0_5_sound` | 977–980, 1003 | The memory relation requires byte reads, 64-bit pointers and the word layout proof. |
| `k0_5_start_elf_stages` | 796 | `FlatHeap` from `c0_high_hoare` (L1329) |
| `k0_5_start_helpers` | 831 | `WordBufAddr` from `c0_high_state` (L857) |
| `k0_5_start_sound` | 515 | `bv64_ofNat_ne0_of_pos` from `c0_high_state` (L39) |
| `k0_5_whnf` | 63 | `imm64` from `k0_5_arena` (L65) |
| `k0_alg` | 3673 | `k0_soundness_meta_of_env_wf` from `k0_red_sound` (L1199) |
| `k0_domain_eval` | 59 | `de_triple_of_eq_l` from `k0_domain_eval_de` (L105) |
| `k0_domain_eval_base` | 290 | `pD` from `k0_domain_proj` (L132) |
| `k0_domain_eval_de` | 21 | `K0EvalSound` from `k0_domain_eval_ht` (L63) |
| `k0_domain_eval_ht` | 20 | `Env` from `k0_domain_eval_base` (L26) |
| `k0_domain_proj` | 17 | `D` from `k0_domain_tok` (L532) |
| `k0_domain_tok` | 67, 175–182, 532 | The recursive token order and its higher-universe predicate domain need a K1 encoding. |
| `k0_fund_aux` | 429 | `RelSubst` from `k0_fund_base` (L149) |
| `k0_fund_base` | 270 | `relTmInf_trans` from `k0_lr_inv` (L115) |
| `k0_fund_de1` | 106 | `FundDefEq` from `k0_fund_ht` (L59) |
| `k0_fund_de2` | 83 | `mkFundDefEqSort` from `k0_fund_de1` (L101) |
| `k0_fund_ht` | 1753 | `substs_wf_eq` from `k0_fund_wf` (L229) |
| `k0_fund_main` | 53 | `fund_de_step` from `k0_fund_de2` (L1718) |
| `k0_fund_w` | 166 | `add_one_eq_succ` from `k0_fund_aux` (L69) |
| `k0_fund_wf` | 179 | `k0_lift_comm_general` from `k0_fund_w` (L717) |
| `k0_inversion` | 13–28 | The Pi, Sigma and W views return nested dependent witnesses. They need a view type and casts for each typing head. |
| `k0_lr_inv` | 1060 | `k0_weaken_has_type` from `k0_weaken` (L982) |
| `k0_lr_inv_step` | 118 | `k0_pi_has_type_inv` from `k0_w_step` (L720) |
| `k0_lr_inv_step2` | 731 | `k0_def_eq_cong_wf` from `k0_w_step` (L357) |
| `k0_lr_rel` | 534 | `ExtCtx` from `k0_lr_subst` (L727) |
| `k0_lr_subst` | 1671 | `Env` from `k0_domain_eval_base` (L26) |
| `k0_red_sound` | 224 | `k0_validity_of_env_wf` from `k0_uniqueness` (L677) |
| `k0_regularity` | 1324 | `K0EmptyBound` from `k0_sort_valid` (L1080) |
| `k0_sort_valid` | 1075 | `K0SortValidity` from `k0_subst_cong` (L217) |
| `k0_subst_cong` | 179 | `k0_weaken_eq_ty` from `k0_transport` (L19) |
| `k0_substitution` | 146 | `k0_weaken_at` from `k0_weaken` (L960) |
| `k0_transport` | 49 | `k0_subst_def_eq_ty` from `k0_substitution` (L1072) |
| `k0_uniqueness` | 488 | `k0_def_eq_ty_pi_inj` from `k0_fund_main` (L311) |
| `k0_w_step` | 36 | `k0_v_max3` from `k0_subst_cong` (L15) |
| `k0_weaken` | 58, 134, 960–980 | Insertion must preserve lookup and every judgment at a shifted cutoff. The variable algebra alone does not prove this. |
